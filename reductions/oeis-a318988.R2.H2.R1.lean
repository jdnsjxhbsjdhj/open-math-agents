import OMAReductions.R_oeis_a318988_R2

-- Reduction oeis-a318988.R2.H2.R1 of step oeis-a318988.R2.H2
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/342629
-- The shift -3 and prefix lemmas adapt my work in PR 374555.
--
-- Write (X,Y) = (2*x,y), with one of y = 2*x+1 and y+3 = 2*x.
-- Remove the largest prime from each of the odd supports of x and y.
-- Order the two remaining sets P,Q so D = A*V - B*T is positive.
-- The flag rev interchanges the columns, including their shifts.
-- The coefficients include all repeated factors and the 2 in 2*x.
-- For each P,Q there are finitely many u,v. Both missing primes
-- are recovered by division. When 5 occurs, one prefix has size >= 2.
-- The two remaining tests are open.

namespace OMA.R_oeis_a318988_R2_H2_R1

-- Use the first pair if it contains 5 or if all four numbers avoid 5.
def H1 : Prop :=
  ∀ (P Q : Finset ℕ) (u v : ℕ) (rev : Bool),
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    let f := if rev then 0 else 1
    let g := if rev then 1 else 0
    let D := A*V-B*T
    let N := v*B+g-(u*A+f)
    let r := 1 + N*V/(u*D)
    let s := 1 + N*T/(v*D)
    let X := if rev then v*B*s else u*A*r
    let Y := if rev then u*A*r else v*B*s
    let I := if rev then insert s Q else insert r P
    let J := if rev then insert r P else insert s Q
    let m := (Y-1)/2
    let S := I ∪ J
    P.Nonempty → Q.Nonempty → 0 < T → 5 ≤ u*A → B*T < A*V →
    u*D < V*(B*T) → v ∣ T*(u*A+f-g) → u ∣ V*(s-1) → (s-1)*D < B*T →
    r.Prime → s.Prime → (∀ p ∈ P, p < r) → (∀ q ∈ Q, q < s) →
    v*V*(s-1) = u*T*(r-1) →
    (5 ∈ I ∪ J → 2 ≤ P.card ∨ 2 ≤ Q.card) →
    X = 2*m → Y = 2*m+1 → 25 < m → m % 6 = 5 →
    I = m.primeFactors → J = (2*m+1).primeFactors →
    (5 ∈ S ∨ m%30 = 23) →
    (∀ p ∈ S, (S.filter (· < p)).Nonempty →
      p ≤ ((S.filter (p ≤ ·)).card + 3) * ∏ q ∈ S.filter (· < p), q) →
    2 ≤ (3*m+2).primeFactors.card → 2 ≤ (6*m+1).primeFactors.card →
    (6*m+1).totient ≠ 2*(3*m+2).totient

-- Use the second pair if one of its members is divisible by 5.
def H2 : Prop :=
  ∀ (P Q : Finset ℕ) (u v : ℕ) (rev : Bool),
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    let f := if rev then 3 else 0
    let g := if rev then 0 else 3
    let D := A*V-B*T
    let N := v*B+g-(u*A+f)
    let r := 1 + N*V/(u*D)
    let s := 1 + N*T/(v*D)
    let X := if rev then v*B*s else u*A*r
    let Y := if rev then u*A*r else v*B*s
    let I := if rev then insert s Q else insert r P
    let J := if rev then insert r P else insert s Q
    let m := (Y-1)/6
    let S := I ∪ J
    P.Nonempty → Q.Nonempty → 0 < T → 5 ≤ u*A → B*T < A*V →
    u*D < V*(B*T) → v ∣ T*(u*A+f-g) → u ∣ V*(s-1) → (s-1)*D < B*T →
    r.Prime → s.Prime → (∀ p ∈ P, p < r) → (∀ q ∈ Q, q < s) →
    v*V*(s-1) = u*T*(r-1) →
    (5 ∈ I ∪ J → 2 ≤ P.card ∨ 2 ≤ Q.card) →
    X = 2*(3*m+2) → Y = 6*m+1 → 25 < m → m % 6 = 5 →
    I = (3*m+2).primeFactors → J = (6*m+1).primeFactors →
    5 ∈ S →
    (∀ p ∈ S, (S.filter (· < p)).Nonempty →
      p ≤ ((S.filter (p ≤ ·)).card + 3) * ∏ q ∈ S.filter (· < p), q) →
    2 ≤ m.primeFactors.card → 2 ≤ (2*m+1).primeFactors.card →
    (2*m+1).totient ≠ 2*m.totient

open Nat Finset

lemma density {n r : ℕ} (hn : 0 < n) (hr : r ∈ n.primeFactors) :
    r * n.totient ≤ (r - 1) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨m, rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    rw [mul_left_comm (r - 1) r m]
    refine Nat.mul_le_mul_left r ?_
    by_cases h : r ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      have hlt : m < r * m := by
        have := Nat.mul_le_mul_right m hp.two_le
        omega
      exact ih m hlt hm (Nat.mem_primeFactors.mpr ⟨hp, h, hm.ne'⟩)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_left (r - 1) (Nat.totient_le m)

lemma all_one {n p : ℕ} (hn : 0 < n) (hp : 1 < p)
    (h : ∀ q ∈ n.primeFactors, p ∣ q-1) : n % p = 1 := by
  have aux (l : List ℕ) : (∀ q ∈ l, q % p = 1) → l.prod % p = 1 := by
    induction l with
    | nil =>
      intro _
      exact Nat.mod_eq_of_lt hp
    | cons q l ih =>
      intro g
      have hq := g q (List.mem_cons.mpr (.inl rfl))
      have hl := ih (fun r hr => g r (List.mem_cons.mpr (.inr hr)))
      rw [List.prod_cons, Nat.mul_mod, hq, hl, one_mul, Nat.mod_eq_of_lt hp]
  rw [← Nat.prod_primeFactorsList hn.ne']
  apply aux
  intro q hq
  have hd := h q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  have hq1 : 1 ≤ q := (Nat.prime_of_mem_primeFactorsList hq).pos
  calc
    q % p = (q-1+1) % p := by rw [Nat.sub_add_cancel hq1]
    _ = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt hp,
        zero_add, Nat.mod_eq_of_lt hp]

lemma pair_dvd {n r : ℕ} (_hn : 0 < n) (ho : Odd n) (hr : r ∈ n.primeFactors)
    (hc : 2 ≤ n.primeFactors.card) : 2*(r-1) ∣ n.totient := by
  have hcard : 0 < (n.primeFactors.erase r).card := by
    rw [Finset.card_erase_of_mem hr]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  have hd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hn2 : ¬ 2 ∣ n := by
    rw [Nat.odd_iff] at ho
    omega
  have hp2 : ¬ 2 ∣ p := fun d => hn2 (d.trans hd)
  have he : 2 ∣ p-1 := by omega
  have hprod : 2 ∣ ∏ q ∈ n.primeFactors.erase r, (q-1) :=
    he.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q-1) hp)
  rw [Nat.totient_eq_div_primeFactors_mul,
    ← Finset.prod_erase_mul n.primeFactors (fun q : ℕ => q-1) hr]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hprod dvd_rfl) _

lemma pure {n : ℕ} (hn : 1 < n) (hc : n.primeFactors.card < 2) :
    ∃ p a : ℕ, p.Prime ∧ p ∣ n ∧ n = p^(a+1) ∧ n.totient = p^a*(p-1) := by
  have h : IsPrimePow n := by
    by_contra hnot
    have hcard := Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hnot)
    omega
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
  cases k with
  | zero => omega
  | succ a =>
    exact ⟨p, a, hp, dvd_pow_self p (Nat.succ_ne_zero a), rfl,
      Nat.totient_prime_pow_succ hp a⟩

lemma both_pure {x y : ℕ} (hx : 11 < x) (hgap : y = 2*x+3 ∨ y+3 = 2*x)
    (he : y.totient = 2*x.totient) (hco : x.Coprime y)
    (hc : x.primeFactors.card < 2) (hd : y.primeFactors.card < 2) : False := by
  obtain ⟨p, a, hp, hpx, ex, tx⟩ := pure (show 1 < x by omega) hc
  obtain ⟨q, b, hq, hqy, ey, ty⟩ := pure (show 1 < y by omega) hd
  have step (r n : ℕ) (hr : 1 ≤ r) :
      r^(n+1) = r^n * (r-1) + r^n := by
    calc
      r^(n+1) = r^n * r := pow_succ r n
      _ = r^n * (r-1+1) := by rw [Nat.sub_add_cancel hr]
      _ = _ := by rw [mul_add, mul_one]
  have sx : x = x.totient + p^a := by
    rw [tx]
    exact ex.trans (step p a hp.pos)
  have sy : y = y.totient + q^b := by
    rw [ty]
    exact ey.trans (step q b hq.pos)
  have divpow {r n : ℕ} (h : r^n ≠ 1) : r ∣ r^n := by
    cases n with
    | zero => simp at h
    | succ n => rw [pow_succ]; exact dvd_mul_left _ _
  by_cases ha : p^a = 1
  · have five : q^b = 5 := by omega
    have hdiv := divpow (r := q) (n := b) (by omega)
    rw [five] at hdiv
    have hle := Nat.le_of_dvd (show 0 < 5 by decide) hdiv
    rw [pow_succ, five] at ey
    omega
  by_cases hb : q^b = 1
  · have two : p^a = 2 := by omega
    have hdiv := divpow (r := p) (n := a) (by omega)
    rw [two] at hdiv
    have hle := Nat.le_of_dvd (show 0 < 2 by decide) hdiv
    rw [pow_succ, two] at ex
    omega
  have disjoint (r : ℕ) (hr : r.Prime) (dx : r ∣ x) (dy : r ∣ y) : False := by
    have h := Nat.dvd_gcd dx dy
    rw [hco.gcd_eq_one] at h
    exact (ne_of_gt hr.one_lt) (Nat.dvd_one.mp h)
  have hpt : p ∣ q^b * (q-1) := by
    rw [← ty, he, tx]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (divpow ha) _) _
  have hpq : p ∣ q-1 := by
    apply (hp.dvd_mul.mp hpt).resolve_left
    intro h
    apply disjoint p hp hpx
    rw [ey, pow_succ]
    exact dvd_mul_of_dvd_left h _
  have hqt : q ∣ 2 * (p^a * (p-1)) := by
    rw [← tx, ← he, ty]
    exact dvd_mul_of_dvd_left (divpow hb) _
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hn : ¬ q ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (show 0 < 2 by decide) h
    have htwo : q = 2 := by omega
    rw [htwo] at hqy
    omega
  have hqp : q ∣ p-1 := by
    apply (hq.dvd_mul.mp ((hq.dvd_mul.mp hqt).resolve_left hn)).resolve_left
    intro h
    refine disjoint q hq ?_ hqy
    rw [ex, pow_succ]
    exact dvd_mul_of_dvd_left h _
  have hle := Nat.le_of_dvd (show 0 < q-1 by omega) hpq
  have hge := Nat.le_of_dvd (show 0 < p-1 by omega) hqp
  omega

lemma wide {n : ℕ} (hn : 25 < n) (hc : 2 ≤ n.primeFactors.card) :
    n.totient+5 < n := by
  have np : ¬ n.Prime := by
    intro h
    rw [h.primeFactors, Finset.card_singleton] at hc
    omega
  have pos : 0 < n := by omega
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have f := hp.mem_primeFactors (Nat.minFac_dvd n) pos.ne'
  have d := density pos f
  have m := Nat.minFac_sq_le_self pos np
  have i := hp.pos
  by_contra! h
  have r := Nat.mul_le_mul_left n.minFac h
  have u : (n.minFac-1)*n+n = n.minFac*n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel i]
  rw [Nat.mul_add] at r
  have b : n ≤ n.minFac*5 := by omega
  have w : n.minFac ≤ 5 :=
    Nat.le_of_mul_le_mul_left ((pow_two n.minFac).symm.le.trans (m.trans b)) i
  omega

lemma from_x {x y : ℕ} (hx : 15 < x) (hgap : y = 2*x+3 ∨ y+3 = 2*x)
    (he : y.totient = 2*x.totient) (hco : x.Coprime y) (oy : Odd y)
    (lo : ∀ p : ℕ, p.Prime → p ∣ x → 5 ≤ p) (hc : x.primeFactors.card < 2)
    (hd : 2 ≤ y.primeFactors.card) : False := by
  obtain ⟨p, a, hp, hpx, ex, tx⟩ := pure (show 1 < x by omega) hc
  have hp5 := lo p hp hpx
  have hy : 0 < y := by omega
  have sx : x = x.totient + p^a := by
    rw [tx, ← Nat.mul_succ, show (p-1).succ = p by omega, ← pow_succ]
    exact ex
  have hw : 2 ≤ p^a := by
    have := wide (show 25 < y by omega) hd
    omega
  have same : y % p = 1 := by
    apply all_one hy hp.one_lt
    intro r hr
    have pr := Nat.prime_of_mem_primeFactors hr
    have hr2 := pr.two_le
    have hne : r ≠ p := by
      intro eq
      have hpy := Nat.dvd_of_mem_primeFactors hr
      rw [eq] at hpy
      have d := Nat.dvd_gcd hpx hpy
      rw [hco.gcd_eq_one] at d
      exact (ne_of_gt hp.one_lt) (Nat.dvd_one.mp d)
    by_contra hn
    have d := pair_dvd hy oy hr hd
    rw [he, tx] at d
    have d' : r-1 ∣ p^a*(p-1) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d
    have co : (r-1).Coprime (p^a) := ((hp.coprime_iff_not_dvd.mpr hn).pow_left a).symm
    obtain ⟨j, hj⟩ := co.dvd_of_dvd_mul_left d'
    have hj2 : 2 ≤ j := by
      by_contra h
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [mul_zero] at hj
        omega
      · rw [mul_one] at hj
        omega
    have bound : 2*(r-1) ≤ p-1 := by
      rw [hj, mul_comm 2]
      exact Nat.mul_le_mul_left _ hj2
    have den : (r-1+1)*(2*x.totient) ≤ (r-1)*(2*(x.totient+p^a)+3) := by
      rw [Nat.sub_add_cancel (show 1 ≤ r by omega), ← sx, ← he]
      exact (density hy hr).trans (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.add_mul, one_mul, show 2*(x.totient+p^a)+3 = 2*x.totient+(2*p^a+3) by ring,
      Nat.mul_add] at den
    have strict : (r-1)*(2*p^a+3) < 2*x.totient := by
      calc
        _ < (r-1)*(4*p^a) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = 2*p^a*(2*(r-1)) := by ring
        _ ≤ 2*p^a*(p-1) := Nat.mul_le_mul_left _ bound
        _ = 2*x.totient := by rw [tx, mul_assoc]
    omega
  have hy1 : p ∣ y-1 := by
    refine ⟨y/p, ?_⟩
    have := Nat.mod_add_div y p
    omega
  have h2x : p ∣ 2*x := dvd_mul_of_dvd_right hpx _
  rcases hgap with hgap | hgap
  · rw [show y-1 = 2*x+2 by omega] at hy1
    have d := (Nat.dvd_add_iff_right h2x).mpr hy1
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  · rw [show 2*x = y-1+4 by omega] at h2x
    have d := (Nat.dvd_add_iff_right hy1).mpr h2x
    have := Nat.le_of_dvd (by decide : 0 < 4) d
    omega

lemma from_y {x y : ℕ} (hx : 25 < x) (hgap : y = 2*x+3 ∨ y+3 = 2*x)
    (he : y.totient = 2*x.totient) (ox : Odd x)
    (lo : ∀ p : ℕ, p.Prime → p ∣ y → 5 ≤ p)
    (hc : 2 ≤ x.primeFactors.card) (hd : y.primeFactors.card < 2) : False := by
  obtain ⟨p, a, hp, hy, ey, ty⟩ := pure (show 1 < y by omega) hd
  have hx0 : 0 < x := by omega
  have hp5 := lo p hp hy
  have mul4 (r : ℕ) (hr : r ∈ x.primeFactors) : 4*(r-1) ∣ y.totient := by
    rw [he, show 4*(r-1) = 2*(2*(r-1)) by omega]
    exact Nat.mul_dvd_mul dvd_rfl (pair_dvd hx0 ox hr hc)
  have hpbig : 5 < p := by
    by_contra hn
    have pe : p = 5 := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < x.primeFactors.card by omega)
    have nx : ¬ 2 ∣ x := by
      rw [Nat.odd_iff] at ox
      omega
    have nr : ¬ 2 ∣ r := fun d => nx (d.trans (Nat.dvd_of_mem_primeFactors hr))
    have dr : 2 ∣ r-1 := by omega
    have h8 : 8 ∣ y.totient :=
      (Nat.mul_dvd_mul (dvd_refl 4) dr).trans (mul4 r hr)
    rw [ty, pe, show (5 : ℕ)-1 = 4 by decide] at h8
    have even : 2 ∣ (5 : ℕ)^a := by omega
    have := Nat.prime_two.dvd_of_dvd_pow even
    omega
  have sy : y = y.totient + p^a := by
    rw [ty]
    calc
      y = p^a * p := ey.trans (pow_succ p a)
      _ = p^a * (p-1+1) := by rw [Nat.sub_add_cancel hp.pos]
      _ = _ := by rw [mul_add, mul_one]
  have hw : 1 < p^a := by
    have := wide hx hc
    omega
  have factors (r : ℕ) (hr : r ∈ x.primeFactors) : p ∣ r-1 := by
    by_contra hn
    have hr1 := (Nat.prime_of_mem_primeFactors hr).one_lt
    have h4 : ¬ p ∣ 4 := by
      intro h
      have := Nat.le_of_dvd (show 0 < 4 by decide) h
      omega
    have co : p.Coprime (4*(r-1)) :=
      hp.coprime_iff_not_dvd.mpr (fun h => hn ((hp.dvd_mul.mp h).resolve_left h4))
    have dv := mul4 r hr
    rw [ty] at dv
    have dr : 4*(r-1) ∣ p-1 := (co.pow_left a).symm.dvd_of_dvd_mul_left dv
    have le := Nat.le_of_dvd (show 0 < p-1 by omega) dr
    have den : r * y.totient ≤ (r-1)*(y+3) := by
      calc
        r * y.totient = 2 * (r*x.totient) := by rw [he, mul_left_comm]
        _ ≤ 2 * ((r-1)*x) := Nat.mul_le_mul_left 2 (density hx0 hr)
        _ = (r-1)*(2*x) := mul_left_comm _ _ _
        _ ≤ (r-1)*(y+3) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add] at den
    have e1 : r*y = (r-1)*y + y := by
      calc
        r*y = (r-1+1)*y := by rw [Nat.sub_add_cancel (show 1 ≤ r by omega)]
        _ = _ := by rw [add_mul, one_mul]
    have e2 : r*y = r*y.totient + r*p^a := by
      exact (congrArg (fun z : ℕ => r*z) sy).trans (mul_add _ _ _)
    have e3 : (r+3*(r-1))*p^a ≤ y := by
      rw [ey, pow_succ, mul_comm (p^a) p]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [add_mul] at e3
    have gt := Nat.mul_lt_mul_of_pos_left hw (show 0 < 3*(r-1) by omega)
    rw [mul_one] at gt
    omega
  have xm := all_one hx0 hp.one_lt factors
  have ym := Nat.mod_eq_zero_of_dvd hy
  have em : (2*x) % p = 2 := by
    rw [Nat.mul_mod, xm, Nat.mod_eq_of_lt (show 2 < p by omega), mul_one]
    exact Nat.mod_eq_of_lt (by omega)
  rcases hgap with h | h
  · rw [h, Nat.add_mod, em, Nat.mod_eq_of_lt (show 3 < p by omega),
      Nat.mod_eq_of_lt (show 2+3 < p by omega)] at ym
    omega
  · rw [← h, Nat.add_mod, ym, zero_add, Nat.mod_eq_of_lt (show 3 < p by omega),
      Nat.mod_eq_of_lt (show 3 < p by omega)] at em
    omega

lemma many {x y : ℕ} (hx : 25 < x) (hgap : y = 2*x+3 ∨ y+3 = 2*x)
    (he : y.totient = 2*x.totient) (hco : x.Coprime y) (ox : Odd x) (oy : Odd y)
    (lx : ∀ p : ℕ, p.Prime → p ∣ x → 5 ≤ p) (ly : ∀ p : ℕ, p.Prime → p ∣ y → 5 ≤ p) :
    2 ≤ x.primeFactors.card ∧ 2 ≤ y.primeFactors.card := by
  rcases lt_or_ge x.primeFactors.card 2 with c | c <;>
    rcases lt_or_ge y.primeFactors.card 2 with d | d
  · exact (both_pure (by omega) hgap he hco c d).elim
  · exact (from_x (by omega) hgap he hco oy lx c d).elim
  · exact (from_y hx hgap he ox ly c d).elim
  · exact ⟨c,d⟩

lemma gaps {m : ℕ} (h : m%6 = 5) :
    m.Coprime (2*m+1) ∧ (3*m+2).Coprime (6*m+1) ∧
    (∀ p : ℕ, p.Prime → p ∣ m*(2*m+1)*(3*m+2)*(6*m+1) → 5 ≤ p) := by
  have large (p : ℕ) (hp : p.Prime)
      (hd : p ∣ m*(2*m+1)*(3*m+2)*(6*m+1)) : 5 ≤ p := by
    by_contra ht
    have h2 := hp.two_le
    have h4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have small : p = 2 ∨ p = 3 := by omega
    rw [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at hd
    rcases small with rfl | rfl <;> omega
  refine ⟨Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_, large⟩
  · intro p hp hx hy
    have h1 : p ∣ 1 := by
      rw [show (1 : ℕ) = (2*m+1) - 2*m by omega]
      exact Nat.dvd_sub hy (dvd_mul_of_dvd_right hx 2)
    have lo := hp.two_le
    have hi := Nat.le_of_dvd (by decide : 0 < 1) h1
    omega
  · intro p hp hx hy
    have h3 : p ∣ 3 := by
      rw [show (3 : ℕ) = 2*(3*m+2) - (6*m+1) by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hx 2) hy
    have lo := large p hp (dvd_mul_of_dvd_right hy _)
    have hi := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

lemma threshold {m : ℕ} (h : m%6 = 5)
    (e : (2*m+1).totient = 2*m.totient) : 25 < m := by
  by_contra! hn
  rcases (show m = 5 ∨ m = 11 ∨ m = 17 ∨ m = 23 by omega) with rfl | rfl | rfl | rfl <;>
    revert e <;> decide

lemma pure_mod {p a n : ℕ} (hp : p.Prime) (e : n = p^(a+1)) (h : n % 3 = 2) :
    n.totient % 3 = 1 := by
  have h1 : p % 3 ≠ 1 := by
    intro h1
    have pow1 (j : ℕ) : p^j % 3 = 1 := by
      induction j with
      | zero => rw [pow_zero, Nat.mod_eq_of_lt (by decide : 1 < 3)]
      | succ j ih =>
        rw [pow_succ, Nat.mul_mod, ih, h1, one_mul, Nat.mod_eq_of_lt (by decide : 1 < 3)]
    rw [e, pow1] at h
    omega
  rw [e, pow_succ, Nat.mul_mod] at h
  have h2 : p % 3 = 2 := by
    by_contra hn
    rw [show p % 3 = 0 by omega, mul_zero] at h
    omega
  rw [h2] at h
  have ha : p^a % 3 = 1 := by omega
  rw [e, Nat.totient_prime_pow_succ hp a, Nat.mul_mod, ha, one_mul, Nat.mod_mod]
  omega

lemma rad_mod {n : ℕ} (hn : 0 < n) (h3 : n % 3 = 2)
    (free : ∀ q ∈ n.primeFactors, ¬ q^2 ∣ n) (ht : ¬ 3 ∣ n.totient) :
    n.totient % 3 = 1 := by
  have sq : Squarefree n := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hd
    have dq : q ∣ n := (Nat.dvd_mul_right q q).trans hd
    apply free q ((Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hq, dq⟩)
    rwa [pow_two]
  have each (q : ℕ) (hq : q ∈ n.primeFactors) : (q-1) % 3 = 1 := by
    have dq := Nat.dvd_of_mem_primeFactors hq
    have dt := Nat.totient_dvd_of_dvd dq
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at dt
    have nq : ¬ 3 ∣ q := by
      intro hq3
      have := hq3.trans dq
      omega
    have nq1 : ¬ 3 ∣ q-1 := fun d => ht (d.trans dt)
    omega
  have prod1 (S : Finset ℕ) :
      (∀ q ∈ S, (q-1) % 3 = 1) → (∏ q ∈ S, (q-1)) % 3 = 1 := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [prod_empty, Nat.mod_eq_of_lt (by decide : 1 < 3)]
    | @insert q S hq ih =>
      intro h
      have hq1 := h q (mem_insert_self _ _)
      have hs := ih (fun r hr => h r (mem_insert_of_mem hr))
      rw [prod_insert hq, Nat.mul_mod, hq1, hs, one_mul, Nat.mod_eq_of_lt (by decide : 1 < 3)]
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self hn, one_mul]
  exact prod1 n.primeFactors each

lemma pure_low {x y p a : ℕ} (hx : 25 < x) (eg : y = 2*x+1)
    (he : y.totient = 2*x.totient) (hp : p.Prime) (ex : x = p^(a+1)) :
    ∀ q ∈ y.primeFactors, p < q := by
  have hy : 0 < y := by omega
  have tx : x.totient = p^a * (p-1) := by
    rw [ex]
    exact Nat.totient_prime_pow_succ hp a
  have sx : x = x.totient + p^a := by
    rw [tx, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos, ← pow_succ]
    exact ex
  have sy : y = y.totient + (2*p^a+1) := by omega
  have bound (q : ℕ) (hq : q ∈ y.primeFactors) : y ≤ q * (2*p^a+1) := by
    have d := density hy hq
    have pos := (Nat.prime_of_mem_primeFactors hq).pos
    have e1 : (q-1)*y+y = q*y := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
    have e2 : q*y = q*y.totient + q*(2*p^a+1) :=
      (congrArg (fun z : ℕ => q*z) sy).trans (mul_add _ _ _)
    omega
  have ha : a ≠ 0 := by
    intro h
    rw [h, pow_zero] at sy
    have np : ¬ y.Prime := by
      intro pr
      have := Nat.totient_prime pr
      omega
    have r := Nat.minFac_prime (show y ≠ 1 by omega)
    have b := bound y.minFac (r.mem_primeFactors (Nat.minFac_dvd y) hy.ne')
    rw [h, pow_zero, show 2*(1 : ℕ)+1 = 3 by decide] at b
    have m := Nat.minFac_sq_le_self hy np
    have w : y.minFac ≤ 3 :=
      Nat.le_of_mul_le_mul_left ((pow_two y.minFac).symm.le.trans (m.trans b)) r.pos
    omega
  have hpa : p ≤ p^a := Nat.le_of_dvd (pow_pos hp.pos a) (dvd_pow_self p ha)
  intro q hq
  have ne : q ≠ p := by
    intro e
    have py := Nat.dvd_of_mem_primeFactors hq
    rw [e] at py
    have px : p ∣ x := by
      rw [ex]
      exact dvd_pow_self p (Nat.succ_ne_zero a)
    have one : p ∣ 1 := by
      rw [show (1 : ℕ) = y-2*x by omega]
      exact Nat.dvd_sub py (dvd_mul_of_dvd_right px 2)
    exact hp.ne_one (Nat.dvd_one.mp one)
  by_contra hn
  have u := Nat.mul_le_mul_right (p^a) (show q+1 ≤ p by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p (p^a), ← pow_succ, ← ex] at u
  have v := bound q hq
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm q 2 (p^a)] at v
  omega

lemma pure_high {x y p a : ℕ} (hx : 25 < x) (eg : y = 2*x+1)
    (he : y.totient = 2*x.totient) (hp : p.Prime) (ey : y = p^(a+1)) :
    ∀ q ∈ x.primeFactors, p < q := by
  intro q hq
  have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
  have hlt : q*y.totient < (q-1)*y := by
    calc
      _ = 2*(q*x.totient) := by rw [he, Nat.mul_left_comm q 2]
      _ ≤ 2*((q-1)*x) := Nat.mul_le_mul_left 2 (density (by omega) hq)
      _ = (q-1)*(2*x) := by rw [Nat.mul_left_comm 2 (q-1)]
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [ey, Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_left_comm q (p^a),
    Nat.mul_left_comm (q-1) (p^a)] at hlt
  have lt := (Nat.mul_lt_mul_left (pow_pos hp.pos a)).mp hlt
  have hp2 := hp.two_le
  have balance : q*(p-1) + q = (q-1)*p + p := by
    rw [← Nat.mul_succ, ← Nat.succ_mul, show (p-1).succ = p by omega,
      show (q-1).succ = q by omega]
  omega

lemma larger_free {n p a : ℕ} (hp : p.Prime) (ht : n.totient ∣ 2 * (p^a*(p-1)))
    (h : ∀ q ∈ n.primeFactors, p < q) :
    ∀ q ∈ n.primeFactors, ¬ q^2 ∣ n := by
  intro q hq hs
  have pr := Nat.prime_of_mem_primeFactors hq
  have pq := h q hq
  have hp2 := hp.two_le
  have dt := Nat.totient_dvd_of_dvd hs
  rw [show (2 : ℕ) = 1+1 by rfl, Nat.totient_prime_pow_succ pr, pow_one] at dt
  have dv := (dvd_mul_right q (q-1)).trans (dt.trans ht)
  rcases pr.dvd_mul.mp dv with d | d
  · have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  rcases pr.dvd_mul.mp d with d | d
  · exact Nat.not_dvd_of_pos_of_lt hp.pos pq (pr.dvd_of_dvd_pow d)
  · have := Nat.le_of_dvd (show 0 < p-1 by omega) d
    omega

lemma unit_many {x : ℕ} (hx : 25 < x) (h : x%6 = 5)
    (he : (2*x+1).totient = 2*x.totient) :
    2 ≤ x.primeFactors.card ∧ 2 ≤ (2*x+1).primeFactors.card := by
  have mx : x%3 = 2 := by omega
  have my : (2*x+1)%3 = 2 := by omega
  constructor
  · by_contra! hsmall
    obtain ⟨p,a,hp,_,ex,tx⟩ := pure (by omega) hsmall
    have low := pure_low hx rfl he hp ex
    have rel : (2*x+1).totient ∣ 2 * (p^a*(p-1)) := by rw [he, tx]
    have free := larger_free hp rel low
    have tx3 := pure_mod hp ex mx
    have ty3 := rad_mod (by omega) my free (by omega)
    omega
  · by_contra! hsmall
    obtain ⟨p,a,hp,_,ey,ty⟩ := pure (by omega) hsmall
    have high := pure_high hx rfl he hp ey
    have rel : x.totient ∣ 2 * (p^a*(p-1)) := by
      rw [← ty, he]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have free := larger_free hp rel high
    have ty3 := pure_mod hp ey my
    have tx3 := rad_mod (by omega) mx free (by omega)
    omega

lemma unpack {x : ℕ} (hx : 25 < x) (cx : 2 ≤ x.primeFactors.card)
    (low : ∀ p : ℕ, p.Prime → p ∣ x → 5 ≤ p) :
    ∃ (P : Finset ℕ) (a r : ℕ),
      let A := ∏ p ∈ P, p
      let T := ∏ p ∈ P, (p-1)
      P.Nonempty ∧ 0 < T ∧ 5 ≤ a*A ∧ r.Prime ∧ (∀ p ∈ P, p < r) ∧
      x = a*A*r ∧ x.totient = a*T*(r-1) ∧ insert r P = x.primeFactors := by
  have ne : x.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let r := x.primeFactors.max' ne
  have hr : r ∈ x.primeFactors := Finset.max'_mem _ _
  let P := x.primeFactors.erase r
  let a := x / ∏ p ∈ x.primeFactors, p
  refine ⟨P, a, r, ?_⟩
  intro A T
  have np : P.Nonempty := by
    apply Finset.card_pos.mp
    unfold P
    rw [Finset.card_erase_of_mem hr]
    omega
  have top (p : ℕ) (hp : p ∈ P) : p < r :=
    lt_of_le_of_ne (Finset.le_max' _ p (Finset.mem_of_mem_erase hp))
      (Finset.mem_erase.mp hp).1
  have xa : x = a*A*r := by
    have h : A*r = ∏ p ∈ x.primeFactors, p :=
      Finset.prod_erase_mul x.primeFactors (fun p : ℕ => p) hr
    rw [mul_assoc a A r, h]
    exact (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)).symm
  have ex : x.totient = a*T*(r-1) := by
    have h : T*(r-1) = ∏ p ∈ x.primeFactors, (p-1) :=
      Finset.prod_erase_mul x.primeFactors (fun p : ℕ => p-1) hr
    rw [mul_assoc a T (r-1), h]
    exact Nat.totient_eq_div_primeFactors_mul x
  refine ⟨np, ?_, ?_, Nat.prime_of_mem_primeFactors hr, top, xa, ex, Finset.insert_erase hr⟩
  · exact Finset.prod_pos fun p hp =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_lt
  · obtain ⟨p,hp⟩ := np
    have m := Finset.mem_of_mem_erase hp
    have ge := low p (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m)
    have d : p ∣ A := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    have xp : 0 < x := by omega
    rw [xa] at xp
    exact ge.trans (Nat.le_of_dvd (Nat.pos_of_mul_pos_right xp) (dvd_mul_of_dvd_right d a))

lemma sep {P Q : Finset ℕ} (pP : ∀ p ∈ P, Nat.Prime p) (pQ : ∀ q ∈ Q, Nat.Prime q)
    (dis : Disjoint P Q) (ne : (P ∪ Q).Nonempty) :
    (∏ p ∈ P, (p-1))*(∏ q ∈ Q, q) ≠ (∏ q ∈ Q, (q-1))*(∏ p ∈ P, p) := by
  let m := (P ∪ Q).max' ne
  have hm : m ∈ P ∪ Q := Finset.max'_mem _ ne
  have prime (x : ℕ) (hx : x ∈ P ∪ Q) : Nat.Prime x :=
    (mem_union.mp hx).elim (pP x) (pQ x)
  have top (x : ℕ) (hx : x ∈ P ∪ Q) : x ≤ m := Finset.le_max' _ x hx
  have pm := prime m hm
  have avoid (A : Finset ℕ) (f : ℕ → ℕ) :
      (∀ a ∈ A, 0 < f a ∧ f a < m) → ¬ m ∣ ∏ a ∈ A, f a := by
    induction A using Finset.induction_on with
    | empty =>
      intro _ hd
      rw [prod_empty] at hd
      exact pm.not_dvd_one hd
    | @insert a A ha ih =>
      intro h hd
      rw [prod_insert ha] at hd
      rcases pm.dvd_mul.mp hd with d | d
      · obtain ⟨hl, hu⟩ := h a (mem_insert_self _ _)
        exact (not_le_of_gt hu) (Nat.le_of_dvd hl d)
      · exact ih (fun x hx => h x (mem_insert_of_mem hx)) d
  have side (A B : Finset ℕ) (sa : A ⊆ P ∪ Q) (sb : B ⊆ P ∪ Q)
      (ma : m ∈ A) (mb : m ∉ B) :
      (∏ a ∈ A, (a-1))*(∏ b ∈ B, b) ≠ (∏ b ∈ B, (b-1))*(∏ a ∈ A, a) := by
    intro eq
    have da : m ∣ ∏ a ∈ A, a := Finset.dvd_prod_of_mem (fun a : ℕ => a) ma
    have hd : m ∣ (∏ b ∈ B, (b-1))*(∏ a ∈ A, a) := dvd_mul_of_dvd_right da _
    rw [← eq] at hd
    rcases pm.dvd_mul.mp hd with d | d
    · refine avoid A (fun a => a-1) ?_ d
      intro a ha
      have ha2 := (prime a (sa ha)).two_le
      have ham := top a (sa ha)
      omega
    · refine avoid B (fun b => b) ?_ d
      intro b hb
      exact ⟨(prime b (sb hb)).pos, lt_of_le_of_ne (top b (sb hb)) (fun e => mb (e ▸ hb))⟩
  rcases mem_union.mp hm with hp | hq
  · exact side P Q subset_union_left subset_union_right hp (Finset.disjoint_left.mp dis hp)
  · exact (side Q P subset_union_right subset_union_left hq (Finset.disjoint_left.mp dis.symm hq)).symm

lemma missing (U : Finset ℕ) (z : ℕ) (h : ∀ p ∈ U, z ≤ p) :
    z * (∏ p ∈ U, p) ≤ z * (∏ p ∈ U, (p - 1)) + U.card * (∏ p ∈ U, p) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hz := h a (Finset.mem_insert_self a U)
    have hi := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    let A := ∏ p ∈ U, p
    let B := ∏ p ∈ U, (p - 1)
    calc
      z * (a * A) = a * (z * A) := mul_left_comm _ _ _
      _ ≤ (a - 1 + 1) * (z * A) :=
        Nat.mul_le_mul_right _ (show a ≤ a - 1 + 1 by omega)
      _ = (a - 1) * (z * A) + z * A := by ring
      _ ≤ (a - 1) * (z * B + U.card * A) + a * A :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_right _ hz)
      _ = z * ((a - 1) * B) + ((a - 1) * (U.card * A) + a * A) := by ring
      _ ≤ z * ((a - 1) * B) + (a * (U.card * A) + a * A) :=
        Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le a 1)) le_rfl)
      _ = z * ((a - 1) * B) + (U.card + 1) * (a * A) := by ring

lemma below (U : Finset ℕ) : (∏ p ∈ U, (p - 1)) ≤ ∏ p ∈ U, p :=
  Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)

-- Estimate the loss of density from primes at least z, using integers only.
lemma cut_bound (a z r : ℕ) (h : (a.primeFactors.filter (z ≤ ·)).card ≤ r) :
    let P := a.primeFactors.filter (· < z)
    let A := ∏ p ∈ P, p
    let T := ∏ p ∈ P, (p-1)
    z * (a*T) ≤ z * (A*a.totient) + r * (a*A) ∧ A*a.totient ≤ a*T := by
  intro P A T
  let U := a.primeFactors.filter (z ≤ ·)
  let M := ∏ p ∈ U, p
  let N := ∏ p ∈ U, (p-1)
  have hM : 0 < M := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have split : a.primeFactors = P ∪ U := by
    ext p
    simp only [P, U, mem_union, mem_filter]
    constructor
    · intro hp
      exact (lt_or_ge p z).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)
    · exact fun h => h.elim And.left And.left
  have dis : Disjoint P U := by
    rw [Finset.disjoint_left]
    exact fun p hp hq => (not_lt.mpr (mem_filter.mp hq).2) (mem_filter.mp hp).2
  have e := Nat.totient_mul_prod_primeFactors a
  rw [split, Finset.prod_union dis, Finset.prod_union dis] at e
  have cross : A * a.totient * M = a * T * N := by
    change a.totient * (A*M) = a * (T*N) at e
    rw [mul_comm A, mul_assoc a.totient, e, mul_assoc]
  have sub : T ≤ A := below P
  have lb : N ≤ M := below U
  have loss : z*M ≤ z*N + r*M :=
    (missing U z (fun _ hp => (mem_filter.mp hp).2)).trans
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right M h))
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hM
    calc
      _ = a*T*(z*M) := by ring
      _ ≤ a*T*(z*N + r*M) := Nat.mul_le_mul_left _ loss
      _ = z * (a*T*N) + r * (a*T) * M := by ring
      _ ≤ z * (A*a.totient*M) + r * (a*A) * M := by
        rw [cross]
        exact Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r (Nat.mul_le_mul_left a sub)))
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right _ hM
    rw [cross]
    exact Nat.mul_le_mul_left _ lb

lemma compare_gap (a b A B T V z r : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hdiff : z * a.totient * b ≤ z * b.totient * a + 3 * (a * b))
    (h : z * (a * T) ≤ z * (A * a.totient) + r * (a * A))
    (h' : B * b.totient ≤ b * V) (hne : B * T > A * V) :
    z ≤ (r + 3) * (A * B) := by
  have hunit : A * V + 1 ≤ B * T := Nat.succ_le_of_lt hne
  have scaled : (a * b) * z ≤ (a * b) * ((r + 3) * (A * B)) := by
    linarith only [Nat.mul_le_mul_left (a * b * z) hunit,
      Nat.mul_le_mul_left (b * B) h, Nat.mul_le_mul_left (A * B) hdiff,
      Nat.mul_le_mul_left (z * a * A) h']
  exact Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos ha hb)

-- After the least prime, each new prime is bounded by the prefix.
lemma next_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (eq : b.totient = 2*a.totient) (da : 2*a ≤ b+3) (db : b ≤ 2*a+3) (ab : a ≤ b) :
    let S := a.primeFactors ∪ b.primeFactors
    ∀ z ∈ S, (S.filter (· < z)).Nonempty →
      z ≤ ((S.filter (z ≤ ·)).card + 3) * ∏ p ∈ S.filter (· < z), p := by
  intro S z hz ne
  let r := (S.filter (z ≤ ·)).card
  let P := a.primeFactors.filter (· < z)
  let Q := b.primeFactors.filter (· < z)
  have both : S.filter (· < z) = P ∪ Q := by
    ext p
    simp only [S, P, Q, mem_filter, mem_union, or_and_right]
  have dis : Disjoint P Q :=
    ((Nat.disjoint_primeFactors ha.ne' hb.ne').mpr co).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have big : z ≤ a ∨ z ≤ b := by
    rcases Finset.mem_union.mp hz with h | h
    · exact Or.inl (Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors h))
    · exact Or.inr (Nat.le_of_dvd hb (Nat.dvd_of_mem_primeFactors h))
  have zb : z ≤ b := big.elim (fun h => h.trans ab) id
  have sm : z*a.totient ≤ a*b := by
    rw [mul_comm a b]
    exact Nat.mul_le_mul zb (Nat.totient_le a)
  have fwd : z * a.totient * b ≤ z * b.totient * a + 3 * (a*b) := by
    rw [eq]
    linarith only [Nat.mul_le_mul_left (z*a.totient) db, sm]
  have rev : z * b.totient * a ≤ z * a.totient * b + 3 * (b*a) := by
    rw [eq]
    linarith only [Nat.mul_le_mul_left (z*a.totient) da, sm]
  rw [both, Finset.prod_union dis]
  rw [both] at ne
  have d := sep (P := P) (Q := Q)
    (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) dis ne
  have ax := cut_bound a z r (Finset.card_le_card (by
    intro p hp
    obtain ⟨e, f⟩ := Finset.mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_union.mpr (Or.inl e), f⟩))
  have bx := cut_bound b z r (Finset.card_le_card (by
    intro p hp
    obtain ⟨e, f⟩ := Finset.mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_union.mpr (Or.inr e), f⟩))
  rcases lt_or_gt_of_ne d with lt | gt
  · rw [mul_comm (∏ p ∈ P, p) (∏ q ∈ Q, q)]
    exact compare_gap b a _ _ _ _ z r hb ha rev bx.1 ax.2
      (by rw [mul_comm, mul_comm (∏ q ∈ Q, q)]; exact lt)
  · exact compare_gap a b _ _ _ _ z r ha hb fwd ax.1 bx.2
      (by rw [mul_comm, mul_comm (∏ p ∈ P, p)]; exact gt)

lemma eliminate {A B T V u v r s f g : ℕ}
    (gap : v*B*s+g = u*A*r+f) (eq : v*V*(s-1) = u*T*(r-1))
    (hr : 1 < r) (hs : 1 < s) :
    (r-1)*(u*(A*V)) + (u*A+f)*V = (r-1)*(u*(B*T)) + (v*B+g)*V ∧
    (s-1)*(v*(A*V)) + (u*A+f)*T = (s-1)*(v*(B*T)) + (v*B+g)*T := by
  have expanded : v*B*(s-1)+(v*B+g) = u*A*(r-1)+(u*A+f) := by
    calc
      _ = v*B*(s-1+1)+g := by ring
      _ = u*A*(r-1+1)+f := by
        rw [show s-1+1 = s by omega, show r-1+1 = r by omega]
        exact gap
      _ = _ := by ring
  constructor
  · calc
      _ = (u*A*(r-1)+(u*A+f))*V := by ring
      _ = (v*B*(s-1)+(v*B+g))*V := by rw [expanded]
      _ = v*V*(s-1)*B+(v*B+g)*V := by ring
      _ = _ := by rw [eq]; ring
  · calc
      _ = v*V*(s-1)*A+(u*A+f)*T := by ring
      _ = (u*A*(r-1)+(u*A+f))*T := by rw [eq]; ring
      _ = (v*B*(s-1)+(v*B+g))*T := by rw [expanded]
      _ = _ := by ring

lemma scalar_dvd {A B T V u v r s f g : ℕ} (co : u.Coprime v)
    (gap : v*B*s+g = u*A*r+f) (eq : v*V*(s-1) = u*T*(r-1))
    (hr : 1 < r) (_hs : 1 < s) :
    u ∣ V*(s-1) ∧ v ∣ T*(u*A+f-g) := by
  constructor
  · apply co.dvd_of_dvd_mul_left
    rw [← mul_assoc, eq, mul_assoc]
    exact dvd_mul_right _ _
  · have d₁ : v ∣ T*(v*B*s) := by
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right v B) s) T
    have d₂ : v ∣ T*(u*A*(r-1)) := by
      refine ⟨V*(s-1)*A, ?_⟩
      calc
        T*(u*A*(r-1)) = u*T*(r-1)*A := by ring
        _ = v*(V*(s-1)*A) := by rw [← eq]; ring
    have sub : v*B*s - u*A*(r-1) = u*A+f-g := by
      have step : u*A*(r-1) + u*A = u*A*r := by
        rw [← Nat.mul_succ, show (r-1).succ = r by omega]
      omega
    rw [← sub, Nat.mul_sub]
    exact Nat.dvd_sub d₁ d₂

lemma scalar_bound {A B T V u v s f g : ℕ} (ht : 0 < T) (hv : 0 < v)
    (hs : 1 < s) (hV : 0 < V) (du : u ∣ V*(s-1)) (h : g < u*A+f)
    (eq : (s-1)*(v*(A*V-B*T)) = (v*B+g-(u*A+f))*T)
    (lt : B*T < A*V) : u*(A*V-B*T) < V*(B*T) ∧ (s-1)*(A*V-B*T) < B*T := by
  have sp : 0 < s-1 := Nat.sub_pos_of_lt hs
  have dp : 0 < A*V-B*T := Nat.sub_pos_of_lt lt
  have pos := Nat.mul_pos sp (Nat.mul_pos hv dp)
  rw [eq] at pos
  have diff : 0 < v*B+g-(u*A+f) := Nat.pos_of_mul_pos_right pos
  have strict : v*B+g-(u*A+f) < v*B := by omega
  have upper := Nat.mul_lt_mul_of_pos_right strict ht
  rw [← eq, Nat.mul_assoc v B T] at upper
  rw [← Nat.mul_assoc (s-1), Nat.mul_comm (s-1) v, Nat.mul_assoc v] at upper
  have cut := (Nat.mul_lt_mul_left hv).mp upper
  have step := Nat.mul_le_mul_right (A*V-B*T) (Nat.le_of_dvd (Nat.mul_pos hV sp) du)
  rw [Nat.mul_assoc V] at step
  exact ⟨step.trans_lt (Nat.mul_lt_mul_of_pos_left cut hV), cut⟩

-- Orient the two columns so that D = A*V - B*T is positive.
-- One coefficient is bounded and the other divides an explicit integer.
lemma solve_pair {A B T V u v r s f g : ℕ} (ht : 0 < T) (hv : 0 < V)
    (huA : 5 ≤ u*A) (hvB : 5 ≤ v*B) (hg : g ≤ 3) (co : u.Coprime v)
    (gap : v*B*s+g = u*A*r+f) (eq : v*V*(s-1) = u*T*(r-1))
    (hr : 1 < r) (hs : 1 < s) (lt : B*T < A*V) :
    let D := A*V-B*T
    let N := v*B+g-(u*A+f)
    u ∣ V*(s-1) ∧ (s-1)*D < B*T ∧ u*D < V*(B*T) ∧ v ∣ T*(u*A+f-g) ∧ r = 1 + N*V/(u*D) ∧ s = 1 + N*T/(v*D) := by
  intro D N
  have up : 0 < u := Nat.pos_of_mul_pos_right (show 0 < u*A by omega)
  have vp : 0 < v := Nat.pos_of_mul_pos_right (show 0 < v*B by omega)
  have dp : 0 < D := Nat.sub_pos_of_lt lt
  obtain ⟨le,ri⟩ := eliminate gap eq hr hs
  have er : (r-1)*(u*D) = N*V := by
    unfold D N
    rw [Nat.mul_sub, Nat.mul_sub, Nat.sub_mul (v*B+g) (u*A+f)]
    omega
  have es : (s-1)*(v*D) = N*T := by
    unfold D N
    rw [Nat.mul_sub, Nat.mul_sub, Nat.sub_mul (v*B+g) (u*A+f)]
    omega
  obtain ⟨du,dv⟩ := scalar_dvd co gap eq hr hs
  obtain ⟨ub,sb⟩ := scalar_bound ht vp hs hv du (by omega) es lt
  refine ⟨du, sb, ub, dv, ?_, ?_⟩
  · rw [← er, Nat.mul_div_cancel _ (Nat.mul_pos up dp)]
    omega
  · rw [← es, Nat.mul_div_cancel _ (Nat.mul_pos vp dp)]
    omega

lemma exceptions {m : ℕ} (_hm : m%6 = 5)
    (ea : (2*m+1).totient = 2*m.totient)
    (eb : (6*m+1).totient = 2*(3*m+2).totient) :
    m ≠ 77 ∧ m ≠ 179 := by
  constructor
  · intro h
    subst m
    rw [show 6*77+1 = 463 by rfl, show 3*77+2 = 233 by rfl] at eb
    rw [Nat.totient_prime (by decide +kernel : Nat.Prime 233)] at eb
    have := Nat.totient_le 463
    omega
  · intro h
    subst m
    rw [show 2*179+1 = 359 by rfl] at ea
    rw [Nat.totient_prime (by decide +kernel : Nat.Prime 359),
      Nat.totient_prime (by decide +kernel : Nat.Prime 179)] at ea
    omega

lemma two_small {p q s : ℕ} (p5 : 5 ≤ p) (q5 : 5 ≤ q) (five : p = 5 ∨ q = 5)
    (pq : q*(p-1) < p*(q-1)) (qs : q < s) (pr : q.Prime) (ps : s.Prime)
    (b : (s-1)*(p*(q-1)-q*(p-1)) < q*(p-1)) :
    p = 5 ∧ q = 7 ∧ (s = 11 ∨ s = 13) := by
  have ep : p*(q-1)+p = p*q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ q by omega)]
  have eq : q*(p-1)+q = p*q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p by omega),
      Nat.mul_comm q p]
  have hpq : p < q := by omega
  have hp : p = 5 := by omega
  have diff : p*(q-1)-q*(p-1) = q-p := by omega
  rw [diff] at b
  have cut : q-p < p-1 := by
    by_contra! h
    exact (not_le_of_gt b) ((Nat.mul_le_mul_left q h).trans
      (Nat.mul_le_mul_right (q-p) (show q ≤ s-1 by omega)))
  have qtest : ∀ i : Fin 9, 5 < i.val → i.val.Prime → i.val = 7 := by decide
  have hq : q = 7 := qtest ⟨q, by omega⟩ (show 5 < q by omega) pr
  rw [hp, hq] at b
  have stest : ∀ i : Fin 15, 7 < i.val → i.val.Prime → i.val = 11 ∨ i.val = 13 := by
    decide
  exact ⟨hp, hq, stest ⟨s, by omega⟩ (show 7 < s by omega) ps⟩

set_option maxHeartbeats 600000 in
lemma small_data {u v r s f g : ℕ} (hs : s = 11 ∨ s = 13)
    (hu : ¬ 3 ∣ u) (hu4 : ¬ 4 ∣ u) (hv4 : ¬ 4 ∣ v) (huv : u ∣ 6*(s-1))
    (hfg : (f = 1 ∧ g = 0) ∨ (f = 0 ∧ g = 1) ∨ (f = 0 ∧ g = 3) ∨ (f = 3 ∧ g = 0))
    (orient : 2 ∣ u ∨ f = 3 ∨ g = 1)
    (hr : Odd r) (gap : v*7*s+g = u*5*r+f) (eq : v*6*(s-1) = u*4*(r-1)) :
    (u = 1 ∧ v = 2 ∧ r = 31 ∧ s = 11) ∨ (u = 5 ∧ v = 14 ∧ r = 43 ∧ s = 11) := by
  have test : ∀ i : Fin 73, ¬ 3 ∣ i.val → ¬ 4 ∣ i.val →
      (i.val ∣ 60 → i.val = 1 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 10) ∧
      (i.val ∣ 72 → i.val = 1 ∨ i.val = 2) := by decide
  have ub : u < 73 := by
    have := Nat.le_of_dvd (show 0 < 6*(s-1) by omega) huv
    omega
  have h := test ⟨u, ub⟩ hu hu4
  rw [Nat.odd_iff] at hr
  have bal := (eliminate gap eq (show 1 < r by
    by_contra! hle
    have e : r-1=0 := by omega
    rw [e, Nat.mul_zero] at eq
    rcases hs with rfl | rfl <;> omega) (by omega)).2
  rcases hs with rfl | rfl
  · have cases11 : u = 1 ∨ u = 2 ∨ u = 5 ∨ u = 10 := h.1 huv
    change v*6*10 = u*4*(r-1) at eq
    have line : 2*v+g = 5*u+f := by omega
    have sol : u = 1 ∧ v = 2 ∨ u = 5 ∧ v = 14 := by
      clear * - cases11 orient hfg hv4 line
      omega
    rcases sol with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> clear * - eq <;> omega
  · have cases13 : u = 1 ∨ u = 2 := h.2 huv
    change v*6*12 = u*4*(r-1) at eq
    have line : v+g = 5*u+f := by omega
    clear * - hr cases13 orient hfg hv4 line eq
    rcases cases13 with rfl | rfl <;> omega

-- If both prefixes are singletons and 5 occurs, the oriented
-- equations force one of two exceptional scaled second coordinates.
lemma five_test {P Q : Finset ℕ} {u v r s f g : ℕ}
    (np : P.Nonempty) (nq : Q.Nonempty)
    (lp : ∀ p ∈ P, 5 ≤ p) (lq : ∀ q ∈ Q, 5 ≤ q ∧ Nat.Prime q)
    (tr : ∀ p ∈ P, p < r) (ts : ∀ q ∈ Q, q < s) (hr : Odd r) (hs : s.Prime)
    (hu : ¬ 3 ∣ u) (hu4 : ¬ 4 ∣ u) (hv4 : ¬ 4 ∣ v)
    (fg : (f = 1 ∧ g = 0) ∨ (f = 0 ∧ g = 1) ∨ (f = 0 ∧ g = 3) ∨ (f = 3 ∧ g = 0))
    (orient : 2 ∣ u ∨ f = 3 ∨ g = 1) :
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    v*B*s ≠ 154 → v*B*s ≠ 1078 →
    v*B*s+g = u*A*r+f → v*V*(s-1) = u*T*(r-1) →
    B*T < A*V → (s-1)*(A*V-B*T) < B*T → u ∣ V*(s-1) →
    5 ∈ insert r P ∪ insert s Q → 2 ≤ P.card ∨ 2 ≤ Q.card := by
  by_cases pc : 2 ≤ P.card
  · intro _ _ _ _ _ _ _ _ _ _ _ _
    exact Or.inl pc
  by_cases qc : 2 ≤ Q.card
  · intro _ _ _ _ _ _ _ _ _ _ _ _
    exact Or.inr qc
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp
    (show P.card = 1 by have := Finset.card_pos.mpr np; omega)
  obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp
    (show Q.card = 1 by have := Finset.card_pos.mpr nq; omega)
  have pl := lp p (mem_singleton_self _)
  obtain ⟨ql, qp⟩ := lq q (mem_singleton_self _)
  have rp := tr p (mem_singleton_self _)
  have sq := ts q (mem_singleton_self _)
  simp only [Finset.prod_singleton]
  intro n1 n2 gap eq pq cut du five
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at five
  obtain ⟨rfl,rfl,sc⟩ := two_small pl ql (by omega) pq sq qp hs cut
  rcases small_data sc hu hu4 hv4 du fg orient hr gap eq with h | h <;>
    rcases h with ⟨_,rfl,_,rfl⟩ <;> omega

-- Disjoint nonempty prefixes give a nonzero determinant. The flag
-- reverses the order of the columns, including both shift constants.
set_option maxHeartbeats 350000 in
lemma duo {x y F G : ℕ} (hx : 25 < x) (hy : 25 < y)
    (cx : 2 ≤ x.primeFactors.card) (cy : 2 ≤ y.primeFactors.card)
    (lx : ∀ p : ℕ, p.Prime → p ∣ x → 5 ≤ p) (ly : ∀ p : ℕ, p.Prime → p ∣ y → 5 ≤ p)
    (co : x.Coprime y) (gap : y+G = 2*x+F) (eq : y.totient = 2*x.totient)
    (hfg : (F = 1 ∧ G = 0) ∨ (F = 0 ∧ G = 3))
    (ox : x % 6 = 5) (oy : y % 6 = 5 ∨ y % 6 = 1)
    (a1 : 2*x ≠ 154) (a2 : 2*x ≠ 1078) :
    ∃ (P Q : Finset ℕ) (u v : ℕ) (rev : Bool),
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    let f := if rev then G else F
    let g := if rev then F else G
    let D := A*V-B*T
    let N := v*B+g-(u*A+f)
    let r := 1 + N*V/(u*D)
    let s := 1 + N*T/(v*D)
    let X := if rev then v*B*s else u*A*r
    let Y := if rev then u*A*r else v*B*s
    let I := if rev then insert s Q else insert r P
    let J := if rev then insert r P else insert s Q
    P.Nonempty ∧ Q.Nonempty ∧ 0 < T ∧ 5 ≤ u*A ∧ B*T < A*V ∧
    u*D < V*(B*T) ∧ v ∣ T*(u*A+f-g) ∧ u ∣ V*(s-1) ∧ (s-1)*D < B*T ∧
    r.Prime ∧ s.Prime ∧ (∀ p ∈ P, p < r) ∧ (∀ q ∈ Q, q < s) ∧
    v*V*(s-1) = u*T*(r-1) ∧
    (5 ∈ I ∪ J → 2 ≤ P.card ∨ 2 ≤ Q.card) ∧
    X = 2*x ∧ Y = y ∧ I = x.primeFactors ∧ J = y.primeFactors := by
  obtain ⟨P,a,r,np,ht,la,pr,tr,xa,tx,ip⟩ := unpack hx cx lx
  obtain ⟨Q,b,s,nq,hv,lb,ps,ts,yb,ty,jq⟩ := unpack hy cy ly
  let A := ∏ p ∈ P, p
  let B := ∏ p ∈ Q, p
  let T := ∏ p ∈ P, (p-1)
  let V := ∏ p ∈ Q, (p-1)
  have ex : 2*a*A*r = 2*x := by rw [xa, Nat.mul_assoc 2, Nat.mul_assoc 2]
  have ey : b*B*s = y := yb.symm
  have bal : b*V*(s-1) = 2*a*T*(r-1) := by
    rw [← ty, eq, tx, Nat.mul_assoc 2, Nat.mul_assoc 2]
  have diff : b*B*s+G = 2*a*A*r+F := by rw [ex, ey, gap]
  have gea : 5 ≤ 2*a*A := by rw [Nat.mul_assoc]; exact la.trans (Nat.le_mul_of_pos_left _ (by decide))
  have subP : P ⊆ x.primeFactors := by rw [← ip]; exact Finset.subset_insert _ _
  have subQ : Q ⊆ y.primeFactors := by rw [← jq]; exact Finset.subset_insert _ _
  have lowP (p : ℕ) (h : p ∈ P) : 5 ≤ p ∧ p.Prime :=
    ⟨lx p (Nat.prime_of_mem_primeFactors (subP h)) (Nat.dvd_of_mem_primeFactors (subP h)),
      Nat.prime_of_mem_primeFactors (subP h)⟩
  have lowQ (p : ℕ) (h : p ∈ Q) : 5 ≤ p ∧ p.Prime :=
    ⟨ly p (Nat.prime_of_mem_primeFactors (subQ h)) (Nat.dvd_of_mem_primeFactors (subQ h)),
      Nat.prime_of_mem_primeFactors (subQ h)⟩
  have dis := ((Nat.disjoint_primeFactors (by omega : x ≠ 0) (by omega : y ≠ 0)).mpr co).mono subP subQ
  have ne : B*T ≠ A*V := by
    rw [mul_comm B, mul_comm A]
    exact sep (fun p h => (lowP p h).2) (fun p h => (lowQ p h).2) dis (np.mono Finset.subset_union_left)
  have ax : 2*a ∣ 2*x := ⟨A*r, by rw [← ex, mul_assoc (2*a) A r]⟩
  have by' : b ∣ y := ⟨B*s, by rw [← ey, mul_assoc]⟩
  have c2 : (2*a).Coprime b := by
    apply Nat.Coprime.of_dvd ax by'
    apply Nat.coprime_of_dvd
    intro p hp dp dq
    rcases hp.dvd_mul.mp dp with d | d
    · have h := ly p hp dq
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    · exact hp.not_dvd_one (by rw [← co.gcd_eq_one]; exact Nat.dvd_gcd d dq)
  have ra : Odd r := by
    have d : r ∣ x := by rw [xa]; exact dvd_mul_left _ _
    rw [Nat.odd_iff]
    by_contra hn
    clear * - hn d ox
    have := (show 2 ∣ r by omega).trans d
    omega
  have sb : Odd s := by
    have d : s ∣ y := by rw [yb]; exact dvd_mul_left _ _
    rw [Nat.odd_iff]
    by_contra hn
    clear * - hn d oy
    have := (show 2 ∣ s by omega).trans d
    omega
  have ua : ¬ 3 ∣ 2*a := fun h => (show ¬ 3 ∣ 2*x by clear * - ox; omega) (h.trans ax)
  have ub : ¬ 3 ∣ b := fun h => (show ¬ 3 ∣ y by clear * - oy; omega) (h.trans by')
  have va : ¬ 4 ∣ 2*a := fun h => (show ¬ 4 ∣ 2*x by clear * - ox; omega) (h.trans ax)
  have vb : ¬ 4 ∣ b := fun h => (show ¬ 4 ∣ y by clear * - oy; omega) (h.trans by')
  rcases lt_or_gt_of_ne ne with lt | lt
  · obtain ⟨du,cut,bd,dv,er,es⟩ := solve_pair ht hv gea lb (show G ≤ 3 by clear * - hfg; omega) c2 diff bal
      pr.one_lt ps.one_lt lt
    have check := five_test np nq (fun p h => (lowP p h).1) lowQ tr ts ra ps ua va vb
      (f := F) (g := G) (by clear * - hfg; omega) (.inl (dvd_mul_right _ _))
      (by rw [ey]; clear * - oy; omega) (by rw [ey]; clear * - oy; omega) diff bal lt cut du
    refine ⟨P,Q,2*a,b,false,?_⟩
    simp only [Bool.false_eq_true, if_false]
    rw [← er, ← es]
    exact ⟨np,nq,ht,gea,lt,bd,dv,du,cut,pr,ps,tr,ts,bal,check,ex,ey,ip,jq⟩
  · obtain ⟨du,cut,bd,dv,es,er⟩ := solve_pair hv ht lb gea (show F ≤ 3 by clear * - hfg; omega) c2.symm diff.symm bal.symm
      ps.one_lt pr.one_lt lt
    have check := five_test nq np (fun p h => (lowQ p h).1) lowP ts tr sb pr ub vb va
      (f := G) (g := F) (by clear * - hfg; omega) (by clear * - hfg; omega)
      (by rw [ex]; exact a1) (by rw [ex]; exact a2) diff.symm bal.symm lt cut du
    refine ⟨Q,P,b,2*a,true,?_⟩
    simp only [if_true]
    rw [← es, ← er]
    refine ⟨nq,np,hv,lb,lt,bd,dv,du,cut,ps,pr,ts,tr,bal.symm,?_,ex,ey,ip,jq⟩
    rw [Finset.union_comm]
    exact check

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a318988_R2.H2 := by
  rintro plus minus m hm ⟨ea,eb⟩
  have large := threshold hm ea
  obtain ⟨ca,cb,lo⟩ := gaps hm
  obtain ⟨a1,a2⟩ := exceptions hm ea eb
  have la (p : ℕ) (hp : p.Prime) (d : p ∣ m) : 5 ≤ p :=
    lo p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _)
  have lb (p : ℕ) (hp : p.Prime) (d : p ∣ 2*m+1) : 5 ≤ p :=
    lo p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _)
  have ld (p : ℕ) (hp : p.Prime) (d : p ∣ 3*m+2) : 5 ≤ p :=
    lo p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  have lc (p : ℕ) (hp : p.Prime) (d : p ∣ 6*m+1) : 5 ≤ p :=
    lo p hp (dvd_mul_of_dvd_right d _)
  obtain ⟨ha,hb⟩ := unit_many large hm ea
  obtain ⟨hd,hc⟩ := many (by omega) (.inr (by omega)) eb cb
    (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) ld lc
  have five (n : ℕ) (d : 5 ∣ n) (hn : 0 < n) : 5 ∈ n.primeFactors :=
    (by decide : Nat.Prime 5).mem_primeFactors d hn.ne'
  by_cases side : 5 ∣ 3*m+2 ∨ 5 ∣ 6*m+1
  · have mem : 5 ∈ (3*m+2).primeFactors ∪ (6*m+1).primeFactors :=
      mem_union.mpr (side.imp (fun d => five _ d (by omega)) (fun d => five _ d (by omega)))
    have cut := next_bound (by omega) (by omega) cb eb (by omega) (by omega) (by omega)
    obtain ⟨P,Q,u,v,rev,np,nq,t,ua,lt,bd,dv,du,small,pr,ps,tr,ts,bal,check,ex,ey,ip,jq⟩ :=
      duo (F := 0) (G := 3) (by omega) (by omega) hd hc ld lc cb (by omega) eb
        (by decide) (by omega) (by omega) (by omega) (by omega)
    have h := minus P Q u v rev np nq t ua lt bd dv du small pr ps tr ts bal check
    rw [ex, ey, ip, jq, show (6*m+1-1)/6 = m by omega] at h
    exact h rfl rfl large hm rfl rfl mem cut ha hb ea
  · have mem : 5 ∈ m.primeFactors ∪ (2*m+1).primeFactors ∨ m%30 = 23 := by
      have cls : m%30 = 5 ∨ m%30 = 11 ∨ m%30 = 17 ∨ m%30 = 23 ∨ m%30 = 29 := by
        have h6 : m % 30 % 6 = 5 := (Nat.mod_mod_of_dvd m (by decide : 6 ∣ 30)).trans hm
        omega
      rcases (show 5 ∣ m ∨ 5 ∣ 2*m+1 ∨ m%30 = 23 by
        rcases cls with c | c | c | c | c <;> omega) with d | d | h
      · exact .inl (mem_union.mpr (.inl (five _ d (by omega))))
      · exact .inl (mem_union.mpr (.inr (five _ d (by omega))))
      · exact .inr h
    have cut := next_bound (by omega) (by omega) ca ea (by omega) (by omega) (by omega)
    obtain ⟨P,Q,u,v,rev,np,nq,t,ua,lt,bd,dv,du,small,pr,ps,tr,ts,bal,check,ex,ey,ip,jq⟩ :=
      duo (F := 1) (G := 0) (by omega) (by omega) ha hb la lb ca (by omega) ea
        (by decide) (by omega) (by omega) (by omega) (by omega)
    have h := plus P Q u v rev np nq t ua lt bd dv du small pr ps tr ts bal check
    rw [ex, ey, ip, jq, show (2*m+1-1)/2 = m by omega] at h
    exact h rfl rfl large hm rfl rfl mem cut hd hc eb

end OMA.R_oeis_a318988_R2_H2_R1
