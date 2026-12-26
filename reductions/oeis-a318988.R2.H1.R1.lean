import OMAReductions.R_oeis_a318988_R2

-- Reduction oeis-a318988.R2.H1.R1 of step oeis-a318988.R2.H1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/342629
-- A simultaneous solution requires at least two distinct prime divisors
-- in each argument. Choose the pair containing 5 if there is one.
-- The two tests remove the largest prime z of the doubled argument.
-- For each pair of remaining supports only the divisors b of 2T are tried.
-- The smaller primes are bounded recursively after the least one.
-- Both tests remain open.

namespace OMA.R_oeis_a318988_R2_H1_R1

-- The positive shift, including the class where 5 divides no argument.
def H1 : Prop :=
  ∀ P Q : Finset ℕ, ∀ b : ℕ,
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    let z := 1 + ((b*B+0-3)*T)/(b*(A*V-B*T))
    let y := b*B*z
    let v := (y-3)/2
    let S := P ∪ insert z Q
    2 ≤ P.card → Q.Nonempty → b ∣ 2*T → B*T < A*V → z.Prime →
    (∀ q ∈ Q, q < z) → v.primeFactors = P → insert z Q = y.primeFactors →
    25 < v → v % 6 = 5 → y = 2*v+3 → (5 ∈ S ∨ v % 30 = 29) →
    (∀ p ∈ S, (S.filter (· < p)).Nonempty →
      p ≤ ((S.filter (p ≤ ·)).card + 3) * ∏ q ∈ S.filter (· < p), q) →
    2 ≤ (v+2).primeFactors.card → 2 ≤ (2*v+1).primeFactors.card →
    (2*v+1).totient ≠ 2*(v+2).totient

-- The negative shift when 5 occurs in the second pair.
def H2 : Prop :=
  ∀ P Q : Finset ℕ, ∀ b : ℕ,
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    let z := 1 + ((b*B+3-0)*T)/(b*(A*V-B*T))
    let y := b*B*z
    let v := (y-1)/2
    let S := P ∪ insert z Q
    2 ≤ P.card → Q.Nonempty → b ∣ 2*T → B*T < A*V → z.Prime →
    (∀ q ∈ Q, q < z) → (v+2).primeFactors = P → insert z Q = y.primeFactors →
    25 < v → v % 6 = 5 → y = 2*v+1 → 5 ∈ S →
    (∀ p ∈ S, (S.filter (· < p)).Nonempty →
      p ≤ ((S.filter (p ≤ ·)).card + 3) * ∏ q ∈ S.filter (· < p), q) →
    2 ≤ v.primeFactors.card → 2 ≤ (2*v+3).primeFactors.card →
    (2*v+3).totient ≠ 2*v.totient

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

lemma gaps {v : ℕ} (h : v%6 = 5) :
    v.Coprime (2*v+3) ∧ (v+2).Coprime (2*v+1) ∧
    (∀ p : ℕ, p.Prime → p ∣ v*(v+2)*(2*v+1)*(2*v+3) → 5 ≤ p) := by
  have large (p : ℕ) (hp : p.Prime)
      (hd : p ∣ v*(v+2)*(2*v+1)*(2*v+3)) : 5 ≤ p := by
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
    have h3 : p ∣ 3 := by
      rw [show (3 : ℕ) = (2*v+3) - 2*v by omega]
      exact Nat.dvd_sub hy (dvd_mul_of_dvd_right hx 2)
    have lo := large p hp (dvd_mul_of_dvd_right hy _)
    have hi := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · intro p hp hx hy
    have h3 : p ∣ 3 := by
      rw [show (3 : ℕ) = 2*(v+2) - (2*v+1) by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hx 2) hy
    have lo := large p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy _) _)
    have hi := Nat.le_of_dvd (by decide : 0 < 3) h3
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

lemma threshold {v : ℕ} (hv : v % 6 = 5)
    (h : (2*v+3).totient = 2*v.totient ∧ (2*v+1).totient = 2*(v+2).totient) :
    25 < v := by
  by_contra! hn
  rcases (show v = 5 ∨ v = 11 ∨ v = 17 ∨ v = 23 by omega) with rfl | rfl | rfl | rfl <;>
    revert h <;> decide

lemma solve_last {A B T V b z f g : ℕ} (ht : 0 < T) (hz : 1 < z)
    (hh : f < b*B+g) (h : b*A*V*(z-1) + f*T = b*B*z*T + g*T) :
    B*T < A*V ∧ z = 1 + ((b*B+g-f)*T)/(b*(A*V-B*T)) := by
  have expand : b*B*z*T + g*T = (z-1)*(b*(B*T)) + (b*B+g)*T := by
    calc
      _ = b*B*(z-1+1)*T + g*T := by rw [show z-1+1 = z by omega]
      _ = _ := by ring
  have splitT : (b*B+g)*T = (b*B+g-f)*T + f*T := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hh.le]
  rw [expand, splitT, ← Nat.add_assoc] at h
  have balance : (z-1)*(b*(A*V)) = (z-1)*(b*(B*T)) + (b*B+g-f)*T := by
    calc
      _ = b*A*V*(z-1) := by ac_rfl
      _ = _ := Nat.add_right_cancel h
  have hp : 0 < (b*B+g-f)*T := Nat.mul_pos (Nat.sub_pos_of_lt hh) ht
  have lt : B*T < A*V := by
    by_contra hn
    have le := Nat.mul_le_mul_left (z-1)
      (Nat.mul_le_mul_left b (show A*V ≤ B*T by omega))
    omega
  have factor : (b*B+g-f)*T = (z-1)*(b*(A*V-B*T)) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  have hd : 0 < b*(A*V-B*T) := by
    by_contra hn
    rw [factor, show b*(A*V-B*T) = 0 by omega, Nat.mul_zero] at hp
    omega
  refine ⟨lt, ?_⟩
  rw [factor, Nat.mul_div_cancel _ hd]
  omega

lemma cross {x y f g : ℕ} (co : x.Coprime y) (gap : y+g = 2*x+f)
    (eq : y.totient = 2*x.totient) {z : ℕ} (hz : z ∈ y.primeFactors) :
    let P := x.primeFactors
    let Q := y.primeFactors.erase z
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    let b := y / ∏ p ∈ y.primeFactors, p
    0 < T ∧ b ∣ 2*T ∧ y = b*B*z ∧ b*A*V*(z-1)+f*T = b*B*z*T+g*T := by
  intro P Q A B T V b
  let a := x/A
  have xa : x = a*A := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)).symm
  have yb : y = b*(B*z) := by
    have h : B*z = ∏ p ∈ y.primeFactors, p :=
      Finset.prod_erase_mul y.primeFactors (fun p : ℕ => p) hz
    rw [h]
    exact (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y)).symm
  have yz : y = b*B*z := by rw [mul_assoc b B z]; exact yb
  have ex : x.totient = a*T := Nat.totient_eq_div_primeFactors_mul x
  have ey : y.totient = b*(V*(z-1)) := by
    have h : V*(z-1) = ∏ p ∈ y.primeFactors, (p-1) :=
      Finset.prod_erase_mul y.primeFactors (fun p : ℕ => p-1) hz
    rw [h]
    exact Nat.totient_eq_div_primeFactors_mul y
  have rel : b*(V*(z-1)) = 2*(a*T) := by rw [← ey, eq, ex]
  have cb : b.Coprime a :=
    Nat.Coprime.of_dvd (show b ∣ y from ⟨B*z, yb⟩) (show a ∣ x from ⟨A, xa⟩) co.symm
  refine ⟨?_, ?_, yz, ?_⟩
  · exact Finset.prod_pos fun p hp =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  · apply cb.dvd_of_dvd_mul_left
    rw [mul_left_comm a 2 T, ← rel]
    exact dvd_mul_right _ _
  · calc
      b*A*V*(z-1)+f*T = A*(b*(V*(z-1)))+f*T := by ring
      _ = (2*x+f)*T := by rw [rel, xa]; ring
      _ = (y+g)*T := by rw [gap]
      _ = b*B*z*T+g*T := by rw [← yz, add_mul]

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

-- Keep every prime of x, but recover the largest prime of y by division.
lemma peel {x y f g : ℕ} (hx : 25 < x) (hfg : f ≤ 3 ∧ g ≤ 3)
    (co : x.Coprime y) (gap : y+g = 2*x+f) (eq : y.totient = 2*x.totient)
    (low : ∀ p : ℕ, p.Prime → p ∣ y → 5 ≤ p) (cy : 2 ≤ y.primeFactors.card) :
    ∃ (Q : Finset ℕ) (b : ℕ),
      let P := x.primeFactors
      let A := ∏ p ∈ P, p
      let B := ∏ p ∈ Q, p
      let T := ∏ p ∈ P, (p-1)
      let V := ∏ p ∈ Q, (p-1)
      let z := 1 + ((b*B+g-f)*T)/(b*(A*V-B*T))
      Q.Nonempty ∧ b ∣ 2*T ∧ B*T < A*V ∧ z.Prime ∧ (∀ q ∈ Q, q < z) ∧
      y = b*B*z ∧ insert z Q = y.primeFactors := by
  have ne : y.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let z := y.primeFactors.max' ne
  have hz : z ∈ y.primeFactors := Finset.max'_mem _ _
  let b := y / ∏ p ∈ y.primeFactors, p
  let Q := y.primeFactors.erase z
  let B := ∏ p ∈ Q, p
  have nq : Q.Nonempty := by
    apply Finset.card_pos.mp
    unfold Q
    rw [Finset.card_erase_of_mem hz]
    omega
  have top (q : ℕ) (h : q ∈ Q) : q < z :=
    lt_of_le_of_ne (Finset.le_max' _ q (Finset.mem_of_mem_erase h)) (Finset.mem_erase.mp h).1
  obtain ⟨ht, db, yh, bal⟩ := cross co gap eq hz
  change y = b*B*z at yh
  have yp : 0 < y := by omega
  rw [yh] at yp
  have bp := Nat.pos_of_mul_pos_right yp
  have big : 5 ≤ b*B := by
    obtain ⟨q,hq⟩ := nq
    have m := Finset.mem_of_mem_erase hq
    have ge := low q (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m)
    have d : q ∣ B := Finset.dvd_prod_of_mem (fun p : ℕ => p) hq
    exact ge.trans (Nat.le_of_dvd bp (dvd_mul_of_dvd_right d b))
  have pz := Nat.prime_of_mem_primeFactors hz
  have hh : f < b*B+g := by omega
  obtain ⟨lt, recover⟩ := solve_last ht pz.one_lt hh bal
  refine ⟨Q,b,?_⟩
  dsimp only
  rw [← recover]
  exact ⟨nq,db,lt,pz,top,yh,Finset.insert_erase hz⟩

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2.H1 := by
  intro plus minus v hv e
  have large := threshold hv e
  obtain ⟨ca, cb, lo⟩ := gaps hv
  obtain ⟨ea, eb⟩ := e
  have la (p : ℕ) (hp : p.Prime) (d : p ∣ v) : 5 ≤ p :=
    lo p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _)
  have lb (p : ℕ) (hp : p.Prime) (d : p ∣ v+2) : 5 ≤ p :=
    lo p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _)
  have lc (p : ℕ) (hp : p.Prime) (d : p ∣ 2*v+3) : 5 ≤ p :=
    lo p hp (dvd_mul_of_dvd_right d _)
  have ld (p : ℕ) (hp : p.Prime) (d : p ∣ 2*v+1) : 5 ≤ p :=
    lo p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  obtain ⟨ha,hc⟩ := many large (.inl rfl) ea ca
    (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) la lc
  obtain ⟨hb,hd⟩ := many (by omega) (.inr (by omega)) eb cb
    (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) lb ld
  have five (n : ℕ) (dn : 5 ∣ n) (hn : 0 < n) : 5 ∈ n.primeFactors :=
    (by decide : Nat.Prime 5).mem_primeFactors dn hn.ne'
  by_cases side : 5 ∣ v+2 ∨ 5 ∣ 2*v+1
  · have mem : 5 ∈ (v+2).primeFactors ∪ (2*v+1).primeFactors :=
      mem_union.mpr (side.imp (fun d => five _ d (by omega)) (fun d => five _ d (by omega)))
    obtain ⟨Q,b,nq,db,lt,pr,top,yh,ins⟩ := peel (f := 0) (g := 3)
      (by omega) (by decide) cb (by omega) eb ld hd
    have h := minus (v+2).primeFactors Q b
    dsimp only at h
    rw [← yh, show (2*v+1-1)/2 = v by omega] at h
    have cut := next_bound (by omega) (by omega) cb eb (by omega) (by omega) (by omega)
    rw [← ins] at mem cut
    exact h hb nq db lt pr top rfl ins large hv rfl mem cut ha hc ea
  · have mem : 5 ∈ v.primeFactors ∪ (2*v+3).primeFactors ∨ v%30=29 := by
      have cls : v%30 = 5 ∨ v%30 = 11 ∨ v%30 = 17 ∨ v%30 = 23 ∨ v%30 = 29 := by
        have h6 : v % 30 % 6 = 5 := (Nat.mod_mod_of_dvd v (by decide : 6 ∣ 30)).trans hv
        omega
      rcases (show 5 ∣ v ∨ 5 ∣ 2*v+3 ∨ v%30=29 by
        rcases cls with c | c | c | c | c <;> omega) with d | d | h
      · exact .inl (mem_union.mpr (.inl (five _ d (by omega))))
      · exact .inl (mem_union.mpr (.inr (five _ d (by omega))))
      · exact .inr h
    obtain ⟨Q,b,nq,db,lt,pr,top,yh,ins⟩ := peel (f := 3) (g := 0)
      large (by decide) ca (by omega) ea lc hc
    have h := plus v.primeFactors Q b
    dsimp only at h
    rw [← yh, show (2*v+3-3)/2 = v by omega] at h
    have cut := next_bound (by omega) (by omega) ca ea (by omega) (by omega) (by omega)
    rw [← ins] at mem cut
    exact h ha nq db lt pr top rfl ins large hv rfl mem cut hb hd eb

end OMA.R_oeis_a318988_R2_H1_R1
