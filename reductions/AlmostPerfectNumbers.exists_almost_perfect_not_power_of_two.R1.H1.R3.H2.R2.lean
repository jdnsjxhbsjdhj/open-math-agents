import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3

-- Credit: @winsid96

open Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3_H2_R2

-- Adapted from I. A. N. Shnoudi, On the Almost Perfect Number Conjecture,
-- sections 4–6, https://ai.vixra.org/pdf/2610.0070v1.pdf.
-- Divisibility of N by four makes the final square obstruction immediate.

private lemma no_rectangle {N C w : ℤ} (hn : 4 ≤ N) (hn4 : 4 ∣ N)
    (hc : 1 ≤ C) (hc' : C ≤ N) (hw : 0 < w)
    (eq : w * (C*(N+1) + 3*N - 3 - w) = C^2 - 3*N + 2) : False := by
  let A := C*(N+1) + 3*N - 3
  change w * (A - w) = _ at eq
  rcases lt_trichotomy w A with lt | he | gt
  · have h : A - 1 ≤ w*(A-w) := by
      nlinarith [mul_nonneg (show 0 ≤ w-1 by omega) (show 0 ≤ A-w-1 by omega)]
    unfold A at *
    nlinarith [mul_nonneg (show 0 ≤ C by omega) (show 0 ≤ N-C by omega)]
  · rw [he, sub_self, mul_zero] at eq
    have sq : C^2 % 4 = 0 ∨ C^2 % 4 = 1 := by
      rw [sq, Int.mul_emod]
      have h : C%4 = 0 ∨ C%4 = 1 ∨ C%4 = 2 ∨ C%4 = 3 := by omega
      rcases h with h | h | h | h <;> rw [h] <;> decide
    obtain ⟨k,hk⟩ := hn4
    omega
  · have h : w*(A-w) ≤ -w := by
      nlinarith [mul_nonneg hw.le (show 0 ≤ w-A-1 by omega)]
    unfold A at *
    nlinarith [sq_nonneg C, mul_nonneg (show 0 ≤ C by omega) (show 0 ≤ N+1 by omega)]

private lemma collapse {N p q X Y : ℤ}
    (hn : 4 ≤ N) (hn4 : 4 ∣ N) (hp : N < p) (hq : p < q)
    (hX : p+1 ≤ X) (hY : q+1 ≤ Y)
    (sx : X = p+1 ∨ p^3 ≤ X) (sy : Y = q+1 ∨ q^3 ≤ Y)
    (eq : (N*(p+q-1)-p*q)*X*Y = (p-N)*X+(q-N)*Y) : False := by
  let C := N*(p+q-1)-p*q
  change C*X*Y = _ at eq
  have a : 0 < p-N := by omega
  have b : 0 < q-N := by omega
  have x : 0 < X := by omega
  have y : 0 < Y := by omega
  have c : 1 ≤ C := by
    by_contra! bad
    have z := mul_nonpos_of_nonpos_of_nonneg (show C ≤ 0 by omega) (mul_pos x y).le
    nlinarith only [eq, z, mul_pos a x, mul_pos b y]
  have cap : q < N^2 := by
    have u : N*(p-1) ≤ N^2*(p-N) := by
      have h : p-1 ≤ N*(p-N) := by
        nlinarith [mul_nonneg (show 0 ≤ N-1 by omega) (show 0 ≤ p-N-1 by omega)]
      nlinarith only [mul_le_mul_of_nonneg_left h (by omega : 0 ≤ N)]
    by_contra! bad
    unfold C at c
    nlinarith only [mul_le_mul_of_nonneg_right bad a.le, c, u]
  have left : 1 ≤ C*X-(q-N) := by
    by_contra! h
    have w := mul_nonpos_of_nonpos_of_nonneg (show C*X-(q-N) ≤ 0 by omega) y.le
    nlinarith only [eq, w, mul_pos a x]
  have right : 1 ≤ C*Y-(p-N) := by
    by_contra! h
    have w := mul_nonpos_of_nonpos_of_nonneg (show C*Y-(p-N) ≤ 0 by omega) x.le
    nlinarith only [eq, w, mul_pos b y]
  have rect : (C*X-(q-N))*(C*Y-(p-N)) = (p-N)*(q-N) := by
    linear_combination C * eq
  have smallX : X < p*q := by
    nlinarith only [rect, mul_le_mul_of_nonneg_left right (show 0 ≤ C*X-(q-N) by omega),
      mul_le_mul_of_nonneg_right c x.le, mul_pos a (by omega : 0 < N),
      mul_pos (by omega : 0 < N-1) b, hn]
  have smallY : Y < p*q := by
    nlinarith only [rect, mul_le_mul_of_nonneg_right left (show 0 ≤ C*Y-(p-N) by omega),
      mul_le_mul_of_nonneg_right c y.le, mul_pos b (by omega : 0 < N),
      mul_pos (by omega : 0 < N-1) a, hn]
  have pp : 0 < p := by omega
  have qq : 0 < q := by omega
  have ux : X = p+1 := sx.resolve_right (by
    have h : q < p^2 := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_left h pp, smallX])
  have uy : Y = q+1 := sy.resolve_right (by
    have h : p < q^2 := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_left h qq, smallY])
  rw [ux,uy] at eq
  have hi : C ≤ N := by
    by_contra! bad
    have h : q-N < (N-1)*(p+1) := by nlinarith
    have u : (p-N)*(p+1) < (p+1)*(q+1) := by
      nlinarith only [mul_lt_mul_of_pos_right (show p-N < q+1 by omega)
        (show 0 < p+1 by omega)]
    have v := mul_lt_mul_of_pos_right h (show 0 < q+1 by omega)
    have w := mul_le_mul_of_nonneg_right bad.le
      (mul_pos (show 0 < p+1 by omega) (show 0 < q+1 by omega)).le
    nlinarith only [eq,u,v,w]
  apply no_rectangle hn hn4 c hi (show 0 < p+q-1 by omega)
  unfold C at eq ⊢
  linear_combination eq


private lemma piece {N y A B x z p : ℕ}
    (hB : B = N*y) (hn : Even N)
    (ho : Odd p) (hp : 1 < p) (hz : 0 < z)
    (hx : x = 1+(p-1)*z) (ha : (N-1)*y ≤ A)
    (eq : 1 + A*(x+z) = B*x) :
    let d := B-A
    let K := B-p*d
    N < p ∧ p*d < B ∧ 1 + K*z = d ∧ K*x+p = A+1 ∧ B/d = p ∧ B%d = K := by
  have hx' : 0 < x := by omega
  have ab : A < B := by
    by_contra! bad
    rw [mul_add] at eq
    have := Nat.mul_le_mul_right x bad
    omega
  let d := B-A
  have rel : A+d = B := by omega
  have dx : 1 + A*z = d*x := by
    have s := congrArg (fun t => t*x) rel
    change (A+d)*x = B*x at s
    rw [add_mul] at s
    rw [mul_add] at eq
    omega
  have split : 1 + B*z = d + p*d*z := by
    have e : x + z = 1 + p*z := by
      rw [hx, Nat.sub_mul, one_mul]
      have := Nat.mul_le_mul_right z hp.le
      omega
    calc
      _ = (1 + A*z) + d*z := by rw [← rel]; ring
      _ = d*(x+z) := by rw [dx, mul_add]
      _ = _ := by rw [e]; ring
  have pd : p*d < B := by
    by_contra! bad
    have ge := Nat.mul_le_mul_right z bad
    have hd : d = 1 := by omega
    rw [hd, mul_one] at split
    have be : B = p := Nat.eq_of_mul_eq_mul_right hz (by omega)
    have ev : Even p := be ▸ (show Even B by rw [hB]; exact hn.mul_right y)
    exact Nat.not_even_iff_odd.mpr ho ev
  let K := B-p*d
  have k : 1 + K*z = d := by
    unfold K
    rw [Nat.sub_mul]
    omega
  have kd : K < d := by
    have := Nat.mul_le_mul_left K hz
    omega
  have recover : K + d*p = B := by rw [mul_comm d p]; omega
  have q : B / d = p := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · rw [Nat.succ_mul, mul_comm p d]; omega
  have rem : B % d = K := by
    have h := Nat.mod_add_div B d
    rw [q] at h
    omega
  have u : d ≤ y := by
    rw [Nat.sub_mul, one_mul] at ha
    omega
  have pn : N < p := by
    have w : N*y < (p+1)*y := by
      rw [← hB, Nat.succ_mul]
      have := Nat.mul_le_mul_left p u
      rw [mul_comm d p] at recover
      omega
    have l : N ≤ p := by
      by_contra! bad
      exact (Nat.mul_le_mul_right y bad).not_gt w
    exact lt_of_le_of_ne l (fun e => Nat.not_even_iff_odd.mpr ho (e ▸ hn))
  refine ⟨pn,pd,k,?_,q,rem⟩
  have w : K*(x+z) + p = B := by
    rw [show x+z = 1+p*z by rw [hx, Nat.sub_mul, one_mul]; have := Nat.mul_le_mul_right z hp.le; omega]
    rw [← recover, ← k]
    ring
  rw [mul_add] at w
  change K*x+p = A+1
  omega

private lemma level {y s N B A d p a : ℕ} (hN : N = 2^(a+1))
    (hB : B = N*y) (ha : A = (N-1)*s)
    (hD : d = B-A) (pos : A < B)
    (lt : p*d < B) (hs : y < s) (bound : y ≤ p*(s-y)) :
    2^Nat.log 2 (s/(s-y)) = N := by
  have hn : 0 < N := by rw [hN]; positivity
  have relation : N*(s-y) + d = s := by
    rw [Nat.mul_sub]
    rw [Nat.sub_mul, one_mul] at ha
    have := Nat.mul_le_mul_right s hn
    have := Nat.mul_le_mul_left N hs.le
    omega
  have upper : d < N*(s-y) := by
    by_contra! bad
    have e := Nat.mul_le_mul_left N bound
    have f := Nat.mul_le_mul_left p bad
    rw [mul_left_comm N p] at e
    omega
  have lo : 2^(a+1) ≤ s / (s-y) := by
    rw [Nat.le_div_iff_mul_le (by omega), ← hN]
    omega
  have hi : s / (s-y) < 2^(a+1+1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega), pow_succ, ← hN, mul_right_comm]
    omega
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi, hN]


private lemma geom {p e : ℕ} (hp : p.Prime) (he : 0 < e) (ee : Even e) :
    let z := ∑ i ∈ range e, p^i
    p+1 ≤ z ∧ (z = p+1 ∨ p^3 ≤ z) ∧
    p^e = 1+(p-1)*z ∧ σ 1 (p^e) = p^e+z := by
  have e2 : 2 ≤ e := by obtain ⟨k,hk⟩ := ee; omega
  let z := ∑ i ∈ range e, p^i
  have t : ∑ i ∈ range 2, p^i = p+1 := by
    rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]
  refine ⟨t.symm.le.trans (sum_le_sum_of_subset (range_mono e2)), ?_, ?_, ?_⟩
  · by_cases h : e = 2
    · left
      rw [h]
      exact t
    · right
      have e4 : 3 < e := by obtain ⟨k,hk⟩ := ee; omega
      exact single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr e4)
  · rw [Nat.geomSum_eq hp.two_le e, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one p e)]
    have := Nat.one_le_pow e p hp.pos
    omega
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, sum_range_succ, add_comm]

private lemma abundance {y r : ℕ} (hy : 1 < y) (hr : r.Prime) (dvd : r ∣ y) :
    y < σ 1 y ∧ y ≤ r*(σ 1 y-y) := by
  have hpos : 0 < y/r := Nat.div_pos (Nat.le_of_dvd (by omega) dvd) hr.pos
  have lt : y/r < y := Nat.div_lt_self (by omega) hr.one_lt
  have add : y/r + y ≤ σ 1 y := by
    rw [ArithmeticFunction.sigma_one_apply, ← sum_erase_add _ _ (Nat.mem_divisors.mpr
      ⟨dvd_refl y, by omega⟩)]
    have hm : y/r ∈ y.divisors.erase y :=
      mem_erase.mpr ⟨lt.ne, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd, by omega⟩⟩
    exact Nat.add_le_add_right (single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hm) _
  refine ⟨by omega, ?_⟩
  have := Nat.mul_le_mul_left r (show y/r ≤ σ 1 y-y by omega)
  rwa [Nat.mul_div_cancel' dvd] at this

private lemma top {m : ℕ} (hm : 1 < m) (ho : Odd m) (sq : IsSquare m)
    (multi : ¬ (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ m = p ^ e)) :
    ∃ y p e : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ Even e ∧ 1 < y ∧ Odd y ∧
      IsSquare y ∧ Nat.Coprime (p^e) y ∧ (∀ r ∈ y.primeFactors, r < p) ∧
      m = p^e * y := by
  have hn : m ≠ 0 := by omega
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd hm.ne'
  have ne : m.primeFactors.Nonempty := ⟨r,hr.mem_primeFactors dr hn⟩
  let p := m.primeFactors.max' ne
  have mem : p ∈ m.primeFactors := max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors mem
  have pd := Nat.dvd_of_mem_primeFactors mem
  let y := ordCompl[p] m
  let e := m.factorization p
  have ep : 0 < e := hp.factorization_pos_of_dvd hn pd
  have he : Even e := by
    obtain ⟨s,hs⟩ := sq
    have hsn : s ≠ 0 := by rintro rfl; simp at hs; omega
    unfold e
    rw [hs, Nat.factorization_mul hsn hsn, Finsupp.add_apply]
    exact ⟨_,rfl⟩
  have eq : p^e * y = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hy : 1 < y := by
    by_contra! h
    have yp : 0 < y := Nat.ordCompl_pos p hn
    rw [show y = 1 by omega, mul_one] at eq
    exact multi ⟨p,e,hp,ep,eq.symm⟩
  have yd : y ∣ m := ⟨p^e,eq.symm.trans (mul_comm _ _)⟩
  refine ⟨y,p,e,hp,Odd.of_dvd_nat ho pd,ep,he,hy,Odd.of_dvd_nat ho yd,?_,
    (Nat.coprime_ordCompl hp hn).pow_left e,?_,eq.symm⟩
  · obtain ⟨s,hs⟩ := sq
    have hsn : s ≠ 0 := by rintro rfl; simp at hs; omega
    refine ⟨ordCompl[p] s, ?_⟩
    unfold y
    rw [hs, Nat.ordCompl_mul]
  · intro q hq
    have qd := Nat.dvd_of_mem_primeFactors hq
    have hmq := (Nat.prime_of_mem_primeFactors hq).mem_primeFactors (qd.trans yd) hn
    exact lt_of_le_of_ne (le_max' _ _ hmq) (fun h => Nat.not_dvd_ordCompl hp hn ((congrArg (fun z => z ∣ y) h).mp qd))

private lemma single {y : ℕ} (hy : 1 < y) (hs : IsSquare y) (hc : y.primeFactors.card < 2) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ Even e ∧ y = p^e := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hy.ne'
  have hy' : y ≠ 0 := by omega
  have mem := hp.mem_primeFactors hd hy'
  have pos := card_pos.mpr (show y.primeFactors.Nonempty from ⟨p,mem⟩)
  obtain ⟨q,hq⟩ := card_eq_one.mp (show y.primeFactors.card = 1 by omega)
  have pq := mem_singleton.mp (hq ▸ mem : p ∈ ({q} : Finset ℕ))
  subst q
  refine ⟨p,y.factorization p,hp,hp.factorization_pos_of_dvd hy' hd,?_,?_⟩
  · obtain ⟨s,hs⟩ := hs
    have hsn : s ≠ 0 := by rintro rfl; simp at hs; omega
    rw [hs,Nat.factorization_mul hsn hsn,Finsupp.add_apply]
    exact ⟨_,rfl⟩
  · have eq := Nat.prod_factorization_pow_eq_self hy'
    rw [Finsupp.prod,Nat.support_factorization,hq,prod_singleton] at eq
    exact eq.symm


private lemma two {N p q e f : ℕ} (hN : 4 ≤ N) (h4 : 4 ∣ N) (evenN : Even N)
    (hp : p.Prime) (hq : q.Prime) (ho : Odd p) (lt : p < q)
    (ep : 0 < e) (fp : 0 < f) (ee : Even e) (ef : Even f)
    (eq : 1 + (N-1)*(σ 1 (q^f)*σ 1 (p^e)) = N*(q^f*p^e)) : False := by
  let X := ∑ i ∈ range e, p^i
  let Y := ∑ i ∈ range f, q^i
  obtain ⟨x,sx,px,sp⟩ := geom hp ep ee
  obtain ⟨y,sy,qy,sq⟩ := geom hq fp ef
  have above : N < p := by
    have ge : q^f ≤ σ 1 (q^f) := by rw [sq]; omega
    have a := Nat.mul_le_mul_left (N-1) ge
    have e' : 1 + (N-1)*σ 1 (q^f)*(p^e+X) = N*q^f*p^e := by
      rw [sp, ← mul_assoc (N-1), ← mul_assoc N] at eq
      exact eq
    exact (piece rfl evenN ho hp.one_lt (show 0 < X from lt_of_lt_of_le (by omega) x)
      px a e').1
  have px' : p^e = 1+(p-1)*X := px
  have qy' : q^f = 1+(q-1)*Y := qy
  change σ 1 (p^e) = p^e+X at sp
  change σ 1 (q^f) = q^f+Y at sq
  change p+1 ≤ X at x
  change q+1 ≤ Y at y
  have sx' : (X : ℤ) = p+1 ∨ (p : ℤ)^3 ≤ X := by
    exact_mod_cast (show X = p+1 ∨ p^3 ≤ X from sx)
  have sy' : (Y : ℤ) = q+1 ∨ (q : ℤ)^3 ≤ Y := by
    exact_mod_cast (show Y = q+1 ∨ q^3 ≤ Y from sy)
  apply collapse (N := N) (p := p) (q := q) (by exact_mod_cast hN) (by exact_mod_cast h4)
    (by exact_mod_cast above) (by exact_mod_cast lt)
    (by exact_mod_cast x) (by exact_mod_cast y) sx' sy'
  rw [sp,sq,px',qy'] at eq
  zify [show 1 ≤ N by omega, hp.one_le, hq.one_le] at eq
  linear_combination eq


private lemma square_mod_three {x : ℕ} (sq : IsSquare x) (h : ¬3 ∣ x) :
    x % 3 = 1 := by
  obtain ⟨u,rfl⟩ := sq
  have ne := mt (Nat.dvd_iff_mod_eq_zero.mpr) h
  rw [Nat.mul_mod] at ne ⊢
  have r : u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 := by omega
  rcases r with r | r | r
  · norm_num [r] at ne
  · norm_num [r]
  · norm_num [r]

-- A component quotient of one would make N*y equal to (p+1)^2.
private lemma not_one {N y p : ℕ} (hn : 4 ≤ N) (hn3 : ¬3 ∣ N)
    (hsq : IsSquare y) (hy : 1 < y)
    (small : (N-1)*σ 1 y < N*y)
    (eq : N*y = (p+1)^2) (eq' : p^2+p = (N-1)*σ 1 y + 1) : False := by
  have h3 : Nat.Prime 3 := by decide
  have yn : ¬3 ∣ y := by
    intro hd
    have s := abundance hy h3 hd
    rw [Nat.sub_mul, one_mul] at small
    have b := Nat.mul_le_mul_right (σ 1 y-y) hn
    rw [Nat.mul_sub N] at b
    omega
  have ny : ¬3 ∣ N*y := fun h => (h3.dvd_mul.mp h).elim hn3 yn
  have nmod := square_mod_three (show IsSquare (N*y) by
    rw [eq]; exact ⟨p+1,sq _⟩) ny
  rw [Nat.mul_mod, square_mod_three hsq yn, mul_one, Nat.mod_mod] at nmod
  have hA : 3 ∣ (N-1)*σ 1 y := dvd_mul_of_dvd_left
    (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) _
  have hP : (p^2+p)%3 = 1 := by
    have h := Nat.dvd_iff_mod_eq_zero.mp hA
    omega
  rw [sq,Nat.add_mod,Nat.mul_mod] at hP
  have hp : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
  rcases hp with hp | hp | hp <;> (rw [hp] at hP; norm_num at hP)

/-- A square final component. Everything is computed from the remaining
odd square y, including the dyadic level and the prospective prime. -/
def H1 : Prop :=
  ∀ y : ℕ, 1 < y → Odd y → IsSquare y → 2 ≤ y.primeFactors.card →
    let s := σ 1 y
    let N := 2 ^ Nat.log 2 (s / (s-y))
    let d := N*y - (N-1)*s
    let p := N*y / d
    let K := N*y % d
    4 ≤ N → N < p → p.Prime → (∀ r ∈ y.primeFactors, r < p) →
    1 < K → K*p^2 + p ≠ (N-1)*s + 1

/-- A higher final component. The only possible power and its exponent
are fixed by Euclidean division and the integer logarithm. -/
def H2 : Prop :=
  ∀ y : ℕ, 1 < y → Odd y → IsSquare y → 2 ≤ y.primeFactors.card →
    let s := σ 1 y
    let N := 2 ^ Nat.log 2 (s / (s-y))
    let d := N*y - (N-1)*s
    let p := N*y / d
    let K := N*y % d
    let w := ((N-1)*s + 1 - p) / K
    4 ≤ N → N < p → p.Prime → (∀ r ∈ y.primeFactors, r < p) →
    0 < K → K ∣ (N-1)*s + 1 - p → p^4 ≤ w → IsSquare w → w ≠ p ^ Nat.log p w

theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3.H2 := by
  intro low high a m ha ho hm hsq hmulti h
  obtain ⟨y,p,e,hp,op,ep,ee,hy,oy,sy,cop,largest,meq⟩ := top hm ho hsq hmulti
  let N := 2^(a+1)
  have hn : 4 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a+1 by omega)
  have h4 : 4 ∣ N := pow_dvd_pow 2 (show 2 ≤ a+1 by omega)
  have h2 : Even N := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  have eq : 1 + (N-1)*(σ 1 (p^e)*σ 1 y) = N*(p^e*y) := by
    rw [← mul_assoc, ← pow_succ', meq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop] at h
    exact h
  have size : 2 ≤ y.primeFactors.card := by
    by_contra! bad
    obtain ⟨r,f,hr,fp,ef,yr⟩ := single hy sy bad
    have rd : r ∣ y := by rw [yr]; exact dvd_pow_self _ fp.ne'
    have rp := largest r (hr.mem_primeFactors rd (by omega))
    rw [yr] at eq
    exact two hn h4 h2 hr hp (Odd.of_dvd_nat oy rd) rp fp ep ef ee eq
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd hy.ne'
  have rp := largest r (hr.mem_primeFactors rd (by omega))
  obtain ⟨hs,br⟩ := abundance hy hr rd
  let s := σ 1 y
  let A := (N-1)*s
  let B := N*y
  let d := B-A
  let K := B-p*d
  let z := ∑ i ∈ range e, p^i
  obtain ⟨hz,_,power,sum⟩ := geom hp ep ee
  have wz : 0 < z := lt_of_lt_of_le (by omega : 0 < p+1) hz
  have std : 1 + A*(p^e+z) = B*p^e := by
    rw [sum] at eq
    change 1 + (N-1)*((p^e+z)*s) = N*(p^e*y) at eq
    rw [mul_comm (p^e+z) s, ← mul_assoc (N-1), mul_comm (p^e) y, ← mul_assoc N] at eq
    exact eq
  have ab : A < B := by
    by_contra! bad
    have := Nat.mul_le_mul_right (p^e) bad
    rw [mul_add] at std
    omega
  obtain ⟨lp,pd,rel,key,recover,rem⟩ := piece (B := B) (A := A) (y := y) rfl
    h2 op hp.one_lt wz power (Nat.mul_le_mul_left _ hs.le) std
  have cap : y ≤ p*(s-y) := br.trans (Nat.mul_le_mul_right _ rp.le)
  have levelEq : 2^Nat.log 2 (s/(s-y)) = N :=
    level (a := a) rfl rfl rfl rfl ab pd hs cap
  have pos : 0 < K := Nat.sub_pos_of_lt pd
  change K*p^e+p = A+1 at key
  change B/d = p at recover
  change B%d = K at rem
  by_cases short : e = 2
  · have k : 1 < K := by
      by_contra! bad
      have one : K = 1 := by omega
      have n3 : ¬3 ∣ N := fun hd => (by decide : ¬3 ∣ 2)
        ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
      rw [short,one,one_mul] at key
      apply not_one hn n3 sy hy ab _ key
      change 1 + K*z = d at rel
      have zz : z = p+1 := by
        unfold z
        rw [short,sum_range_succ,sum_range_one,pow_zero,pow_one,add_comm]
      rw [zz,one,one_mul] at rel
      have rebuild : p*d+K = B := by omega
      rw [← rel,one] at rebuild
      change B = _
      rw [← rebuild]
      ring
    have test := low y hy oy sy size
    dsimp only at test
    unfold s at levelEq
    dsimp only [d, B, A, s] at recover rem
    rw [levelEq, recover, rem] at test
    apply test hn lp hp largest k
    rw [← short]
    exact key
  · have e4 : 4 ≤ e := by obtain ⟨u,hu⟩ := ee; omega
    have w : A+1-p = K*p^e := by omega
    have wq : (A+1-p)/K = p^e := Nat.div_eq_of_eq_mul_right pos w
    have test := high y hy oy sy size
    dsimp only at test
    unfold s at levelEq
    dsimp only [d, B, A, s] at recover rem
    unfold K d B A s at wq
    rw [levelEq,recover,rem,wq] at test
    apply test hn lp hp largest pos ⟨p^e,w⟩ (Nat.pow_le_pow_right hp.pos e4)
    · obtain ⟨u,hu⟩ := ee
      exact ⟨p^u, by rw [hu,pow_add]⟩
    · rw [Nat.log_pow hp.one_lt e]

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3_H2_R2
