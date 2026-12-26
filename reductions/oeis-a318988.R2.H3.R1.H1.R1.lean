import OMAReductions.R_oeis_a318988_R2_H3_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/373029
-- For 21 primes on the odd side the primes on the two sides separate
-- sharply. Without 3, the odd side needs at least 140 primes. In both
-- tests the prime sets determine the quadratic values and the index.
-- Both remaining tests are open.

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ q ∈ Q, q.Prime) →
    Disjoint P Q → 2 ∈ P → Q.card = 21 →
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ Q) →
    (∀ p ∈ Q, p ≤ 113) → (∀ p ∈ P, p ≠ 2 → 227 < p) →
    ∀ d : ℕ, d = 1 →
    let A := ∏ p ∈ P, p
    let B := ∏ q ∈ Q, q
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    let g := Nat.gcd T (2*V)
    B*T = 2*A*V + d*g →
    let x := A*((2*V)/g)
    let y := B*(T/g)
    x.primeFactors = P → y.primeFactors = Q → 32 ∣ x →
    (∀ p ∈ P, p ≠ 2 → ¬ p^2 ∣ x) →
    let k := Nat.sqrt ((if d = 3 then y else 3*y)+1) - 2
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i/3 else i)
    1268393623316648 ≤ k → k % 4 = 0 →
    d = (if k%3 = 1 then 3 else 1) →
    k*(k+4) = (if d = 3 then x else 3*x) → F (k+3) ≠ F k

def H2 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ q ∈ Q, q.Prime) →
    Disjoint P Q → 2 ∈ P → 22 ≤ Q.card →
    (3 ∉ Q → 140 ≤ Q.card) →
    ∀ d : ℕ, (d = 1 ∨ d = 3) → (d = 3 → 3 ∉ Q) →
    let A := ∏ p ∈ P, p
    let B := ∏ q ∈ Q, q
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    let g := Nat.gcd T (2*V)
    B*T = 2*A*V + d*g →
    let x := A*((2*V)/g)
    let y := B*(T/g)
    x.primeFactors = P → y.primeFactors = Q → 32 ∣ x →
    let k := Nat.sqrt ((if d = 3 then y else 3*y)+1) - 2
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i/3 else i)
    1268393623316648 ≤ k → k % 4 = 0 →
    d = (if k%3 = 1 then 3 else 1) →
    k*(k+4) = (if d = 3 then x else 3*x) → F (k+3) ≠ F k

open Finset Nat
open OMA.R_oeis_a318988_R2_H3_R1 (exchange even_bound)

lemma cap_y {y : ℕ} (hy : Odd y) (h : 4*y.totient < y) (hc : y.primeFactors.card = 21) :
    ∀ p ∈ y.primeFactors, p ≤ 113 := by
  intro p hp
  by_contra! h113
  have h127 : 127 ≤ p := by
    by_contra! hlt
    have e : ∀ z : Fin 127, z.val.Prime → z.val ≤ 113 := by decide
    exact (not_le_of_gt h113) (e ⟨p, hlt⟩ (Nat.prime_of_mem_primeFactors hp))
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  have large (q : ℕ) (hq : q ∈ y.primeFactors) (hn : q ∉ S) : 79 ≤ q := by
    have h2 : q ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨m, hm⟩ := hy
      omega
    by_contra! hlt
    have e : ∀ z : Fin 79, z.val.Prime → z.val ≠ 2 → z.val ∈ S := by decide
    exact hn (e ⟨q, hlt⟩ (Nat.prime_of_mem_primeFactors hq) h2)
  have v := exchange (fun q => q) (fun q => q-1) (y.primeFactors.erase p) S
    (by rw [card_erase_of_mem hp, hc]; decide)
    (fun q _ => Nat.sub_le _ _) (by
      intro q hq hn r hr _
      have hq' := large q (mem_of_mem_erase hq) hn
      have hr' : 0 < r ∧ r ≤ 73 := by
        simp [S] at hr
        omega
      have eq : q * (r-1) + q = (q-1) * r + r := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (r-1).succ = r by omega, show (q-1).succ = q by omega]
      omega)
  have gain : p * (∏ q ∈ S, q) ≤ 4 * (p-1) * (∏ q ∈ S, (q-1)) := by
    have num : 127 * (∏ q ∈ S, q) ≤ 4 * 126 * (∏ q ∈ S, (q-1)) := by decide
    have step := Nat.mul_le_mul_right (∏ q ∈ S, q) (show p * 126 ≤ (p-1) * 127 by omega)
    rw [mul_assoc (p-1) 127] at step
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 126 by decide)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      step.trans (Nat.mul_le_mul_left (p-1) num)
  have e : (∏ q ∈ y.primeFactors, q) ≤ 4 * ∏ q ∈ y.primeFactors, (q-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ q ∈ S, (q-1) by decide)
    rw [← Finset.mul_prod_erase y.primeFactors (fun q => q) hp,
      ← Finset.mul_prod_erase y.primeFactors (fun q => q-1) hp, mul_assoc p]
    refine (Nat.mul_le_mul_left p v).trans ?_
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      Nat.mul_le_mul_left (∏ q ∈ y.primeFactors.erase p, (q-1)) gain
  have e' := Nat.mul_le_mul_left (y / ∏ q ∈ y.primeFactors, q) e
  rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y), mul_left_comm _ 4,
    ← Nat.totient_eq_div_primeFactors_mul] at e'
  exact (not_le_of_gt h) e'

set_option maxRecDepth 2048 in
lemma force_y {y : ℕ} (hy : Odd y) (h : 4 * y.totient < y)
    (hc : y.primeFactors.card = 21) :
    ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ 61 → p ∣ y := by
  intro p hp hp2 hp61
  by_contra hn
  have hmiss : p ∉ y.primeFactors := fun hmem => hn (Nat.dvd_of_mem_primeFactors hmem)
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83}
  have small : ∀ q ∈ S, 0 < q ∧ q ≤ 83 := by
    intro q hq
    simp [S] at hq
    omega
  have large (q : ℕ) (hq : q ∈ insert p y.primeFactors) (hout : q ∉ S) : 84 ≤ q := by
    have hq' : q.Prime ∧ q ≠ 2 := by
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hp, by omega⟩
      refine ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩
      intro he
      subst q
      have hd := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨m, hm⟩ := hy
      omega
    by_contra! hlt
    have e : ∀ z : Fin 84, z.val.Prime → z.val ≠ 2 → z.val ∈ S := by decide
    exact hout (e ⟨q,hlt⟩ hq'.1 hq'.2)
  -- Restore the missing prime before comparing with the first 22 odd primes.
  have v := exchange (fun q => q) (fun q => q-1) (insert p y.primeFactors) S
    (by rw [card_insert_of_notMem hmiss, show S.card = 22 by decide]; omega)
    (fun q _ => Nat.sub_le _ _) (by
      intro a ha hout b hb _
      have ha' := large a ha hout
      obtain ⟨hb0,hb'⟩ := small b hb
      have eq : a * (b-1) + a = (a-1) * b + b := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (b-1).succ = b by omega, show (a-1).succ = a by omega]
      omega)
  rw [prod_insert hmiss, prod_insert hmiss] at v
  let A := ∏ q ∈ S, q
  let B := ∏ q ∈ S, (q-1)
  have h61 : 60 * A ≤ 61 * (4 * B) := by decide
  have hprod : (p-1) * A ≤ p * (4 * B) := by
    apply Nat.le_of_mul_le_mul_left _ (show (0 : ℕ) < 60 by decide)
    calc
      60 * ((p-1) * A) = (p-1) * (60 * A) := mul_left_comm _ _ _
      _ ≤ (p-1) * (61 * (4 * B)) := Nat.mul_le_mul_left _ h61
      _ = ((p-1) * 61) * (4 * B) := (mul_assoc _ _ _).symm
      _ ≤ (60 * p) * (4 * B) := Nat.mul_le_mul_right _ (by omega)
      _ = 60 * (p * (4 * B)) := mul_assoc _ _ _
  have hpos : 0 < p * B := Nat.mul_pos hp.pos (show 0 < B by decide)
  have e : (∏ q ∈ y.primeFactors, q) ≤ 4 * ∏ q ∈ y.primeFactors, (q-1) := by
    let C := ∏ q ∈ y.primeFactors, q
    let D := ∏ q ∈ y.primeFactors, (q-1)
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      C * (p * B) = (p * C) * B := by ring
      _ ≤ ((p-1) * D) * A := v
      _ = D * ((p-1) * A) := by ring
      _ ≤ D * (p * (4 * B)) := Nat.mul_le_mul_left _ hprod
      _ = (4 * D) * (p * B) := by ring
  have e' := Nat.mul_le_mul_left (y / ∏ q ∈ y.primeFactors, q) e
  rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y), mul_left_comm _ 4,
    ← Nat.totient_eq_div_primeFactors_mul] at e'
  omega

set_option maxRecDepth 2048 in
lemma large_x {x y : ℕ} (h2 : 2 ∣ x) (hxy : x < y)
    (eq : x.totient = 2 * y.totient) (hy : Odd y)
    (hc : y.primeFactors.card = 21) :
    ∀ p ∈ x.primeFactors, p ≠ 2 → 227 < p := by
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}
  have cmp := exchange (fun p => p) (fun p => p - 1) y.primeFactors S
    (by rw [hc, show S.card = 21 by decide]) (fun p _ => Nat.sub_le _ _) (by
      intro p hp hn q hq _
      have hp2 : p ≠ 2 := by
        intro he
        subst p
        have := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨m, hm⟩ := hy
        omega
      have hp79 : 79 ≤ p := by
        by_contra! hlt
        have e : ∀ z : Fin 79, z.val.Prime → z.val ≠ 2 → z.val ∈ S := by decide
        exact hn (e ⟨p, hlt⟩ (Nat.prime_of_mem_primeFactors hp) hp2)
      have hq79 : 0 < q ∧ q ≤ 79 := by
        simp [S] at hq
        omega
      have hmul : p * (q - 1) + p = (p - 1) * q + q := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (q - 1).succ = q by omega, show (p - 1).succ = p by omega]
      omega)
  have hnum : 226 * (∏ q ∈ S, q) ≤ 908 * (∏ q ∈ S, (q - 1)) := by decide
  have hpos : 0 < ∏ q ∈ S, (q - 1) := by decide
  have ratio : 226 * (∏ q ∈ y.primeFactors, q) ≤
      908 * (∏ q ∈ y.primeFactors, (q - 1)) := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [mul_assoc 226, mul_assoc 908]
    refine (Nat.mul_le_mul_left 226 cmp).trans ?_
    rw [mul_left_comm 226, mul_left_comm 908]
    exact Nat.mul_le_mul_left _ hnum
  have lower := Nat.mul_le_mul_left (y / ∏ q ∈ y.primeFactors, q) ratio
  rw [mul_left_comm _ 226, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y),
    mul_left_comm _ 908, ← Nat.totient_eq_div_primeFactors_mul] at lower
  have gap : 227 * (x - 2 * x.totient) < x := by
    have := even_bound x h2
    have : 0 < x := by
      have : 0 < y.totient := Nat.totient_pos.mpr (by omega)
      omega
    omega
  intro p hp hne
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  have hx2 : 2 ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, (Nat.mem_primeFactors.mp hp).2.2⟩
  have sub : ({2, p} : Finset ℕ) ⊆ x.primeFactors := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hx2
    · exact (mem_singleton.mp hq).symm ▸ hp
  have v := exchange (fun q => q) (fun q => q - 1) {2, p} x.primeFactors
    (card_le_card sub) (fun q _ => Nat.sub_le _ _) (by
      intro q hq hn
      exact False.elim (hn (sub hq)))
  have hnot : 2 ∉ ({p} : Finset ℕ) := fun h => hne (mem_singleton.mp h).symm
  simp only [prod_insert hnot, prod_singleton, show (2 : ℕ) - 1 = 1 by decide, one_mul] at v
  have upper := Nat.mul_le_mul_left (x / ∏ q ∈ x.primeFactors, q) v
  rw [mul_left_comm _ (2 * p), ← Nat.totient_eq_div_primeFactors_mul,
    mul_left_comm _ (p - 1), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)] at upper
  have hsum := Nat.add_le_add upper (Nat.le_refl x)
  rw [← Nat.succ_mul, show (p - 1).succ = p by omega,
    Nat.mul_comm 2 p, Nat.mul_assoc p 2] at hsum
  have hx : x ≤ p * (x - 2 * x.totient) := by
    rw [Nat.mul_sub]
    omega
  by_contra! hle
  exact (not_le_of_gt gap) (hx.trans (Nat.mul_le_mul_right _ hle))

lemma simple_x {x y : ℕ} (h : x.totient = 2*y.totient)
    (hy : 0 < y) (cap : ∀ p ∈ y.primeFactors, p ≤ 113)
    (big : ∀ p ∈ x.primeFactors, p ≠ 2 → 227 < p) :
    ∀ p ∈ x.primeFactors, p ≠ 2 → ¬ p^2 ∣ x := by
  intro p hp h2 hsq
  have pr := Nat.prime_of_mem_primeFactors hp
  have large := big p hp h2
  have hd : p ∣ x.totient := by
    obtain ⟨k, hk⟩ := hsq
    rw [hk, pow_two, Nat.mul_assoc, Nat.totient_mul_of_prime_of_dvd pr (dvd_mul_right p k)]
    exact dvd_mul_right _ _
  rw [h] at hd
  have hty : p ∣ y.totient := by
    rcases pr.dvd_mul.mp hd with d | d
    · have := Nat.le_of_dvd (show 0 < 2 by decide) d
      omega
    · exact d
  rw [Nat.totient_eq_div_primeFactors_mul] at hty
  rcases pr.dvd_mul.mp hty with hquot | hprod
  · have hdiv : y / (∏ q ∈ y.primeFactors, q) ∣ y :=
      ⟨∏ q ∈ y.primeFactors, q, (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y)).symm⟩
    have := cap p (pr.mem_primeFactors (hquot.trans hdiv) hy.ne')
    omega
  · obtain ⟨q, hq, hdq⟩ := (pr.prime.dvd_finsetProd_iff (fun q : ℕ => q-1)).mp hprod
    have qlo := (Nat.prime_of_mem_primeFactors hq).two_le
    have qhi := cap q hq
    have := Nat.le_of_dvd (show 0 < q-1 by omega) hdq
    omega

lemma scale_recover {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (co : x.Coprime y)
    (eq : x.totient = 2*y.totient) :
    let P := x.primeFactors
    let Q := y.primeFactors
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    let g := Nat.gcd T (2*V)
    x = (∏ p ∈ P, p)*((2*V)/g) ∧ y = (∏ q ∈ Q, q)*(T/g) := by
  intro P Q T V g
  let A := ∏ p ∈ P, p
  let B := ∏ q ∈ Q, q
  let m := x/A
  let n := y/B
  have xm : x = m*A := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)).symm
  have yn : y = n*B := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y)).symm
  have cn : n.Coprime m :=
    Nat.Coprime.of_dvd (show n ∣ y from ⟨B, yn⟩) (show m ∣ x from ⟨A, xm⟩) co.symm
  have ex : x.totient = m*T := Nat.totient_eq_div_primeFactors_mul x
  have ey : y.totient = n*V := Nat.totient_eq_div_primeFactors_mul y
  have cross : m*T = n*(2*V) := by
    rw [ex, ey] at eq
    rw [eq, Nat.mul_left_comm n 2 V]
  have hm : m*g = 2*V := by
    unfold g
    rw [← Nat.gcd_mul_left, cross, Nat.mul_comm n (2*V), Nat.mul_comm m (2*V),
      Nat.gcd_mul_left, cn.gcd_eq_one, Nat.mul_one]
  have hn : n*g = T := by
    unfold g
    rw [← Nat.gcd_mul_left, ← cross, Nat.mul_comm n T, Nat.mul_comm m T,
      Nat.gcd_mul_left, cn.gcd_eq_one, Nat.mul_one]
  have hg : 0 < g := by
    have hp := Nat.mul_pos (Nat.totient_pos.mpr hx) (Nat.totient_pos.mpr hy)
    by_contra h
    rw [ex, ← hn, show g = 0 by omega, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul] at hp
    exact (Nat.lt_irrefl 0) hp
  change x = A*((2*V)/g) ∧ y = B*(T/g)
  constructor
  · rw [← hm, Nat.mul_div_cancel _ hg, Nat.mul_comm A m]
    exact xm
  · rw [← hn, Nat.mul_div_cancel _ hg, Nat.mul_comm B n]
    exact yn

lemma scale_gap {x y d : ℕ} (hx : 0 < x) (hy : 0 < y) (co : x.Coprime y)
    (eq : x.totient = 2*y.totient) (gap : y = x+d) :
    let A := ∏ p ∈ x.primeFactors, p
    let B := ∏ q ∈ y.primeFactors, q
    let T := ∏ p ∈ x.primeFactors, (p-1)
    let V := ∏ q ∈ y.primeFactors, (q-1)
    B*T = 2*A*V + d*(Nat.gcd T (2*V)) := by
  intro A B T V
  let g := Nat.gcd T (2*V)
  obtain ⟨rx, ry⟩ := scale_recover hx hy co eq
  change x = A*((2*V)/g) at rx
  change y = B*(T/g) at ry
  have xg : x*g = A*(2*V) := by
    rw [rx, Nat.mul_assoc, Nat.div_mul_cancel (show g ∣ 2*V from Nat.gcd_dvd_right _ _)]
  have yg : y*g = B*T := by
    rw [ry, Nat.mul_assoc, Nat.div_mul_cancel (show g ∣ T from Nat.gcd_dvd_left _ _)]
  calc
    B*T = y*g := yg.symm
    _ = x*g + d*g := (congrArg (· * g) gap).trans (Nat.add_mul _ _ _)
    _ = 2*A*V + d*g := by rw [xg, Nat.mul_left_comm A 2 V, Nat.mul_assoc 2 A V]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4096 in
lemma sieve_products :
    let S := (Finset.range 821).filter fun p => 3 < p ∧ (p.Coprime 223092870 ∨ (p ≤ 23 ∧ p.Prime))
    S.card = 139 ∧ (∏ p ∈ S, p) ≤ 4 * (∏ p ∈ S, (p-1)) ∧
      0 < (∏ p ∈ S, (p-1)) := by
  decide

-- Only 139 terms are needed to contradict a density strictly below 1/4.
lemma many {y : ℕ} (hy : Odd y) (hn : ¬ 3 ∣ y) (h : 4*y.totient < y) :
    140 ≤ y.primeFactors.card := by
  let S := (Finset.range 821).filter fun p => 3 < p ∧ (p.Coprime 223092870 ∨ (p ≤ 23 ∧ p.Prime))
  have card : S.card = 139 := sieve_products.1
  have large (p : ℕ) (hp : p ∈ y.primeFactors) (hout : p ∉ S) : 821 ≤ p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have gt : 3 < p := by
      have pv := Nat.dvd_of_mem_primeFactors hp
      have p2 := pr.two_le
      have a : p ≠ 2 := by rintro rfl; rw [Nat.odd_iff] at hy; omega
      have b : p ≠ 3 := by rintro rfl; contradiction
      omega
    by_contra! hlt
    apply hout
    refine mem_filter.mpr ⟨mem_range.mpr hlt, gt, ?_⟩
    by_cases small : p ≤ 23
    · exact Or.inr ⟨small, pr⟩
    left
    apply pr.coprime_iff_not_dvd.mpr
    rw [show 223092870 = 2*3*5*7*11*13*17*19*23 by decide]
    simp only [pr.dvd_mul]
    intro hv
    rcases hv with (((((((a|a)|a)|a)|a)|a)|a)|a)|a <;>
      have := Nat.le_of_dvd (by decide) a <;> omega
  by_contra! hc
  have v := exchange (fun p => p) (fun p => p-1) y.primeFactors S (by omega)
    (fun p _ => Nat.sub_le _ _) (by
      intro p hp hn q hq _
      have hp' := large p hp hn
      have hq' := mem_range.mp (mem_filter.mp hq).1
      have hq0 := (mem_filter.mp hq).2.1
      have e : p*(q-1)+p = (p-1)*q+q := by
        rw [← Nat.mul_succ, ← Nat.succ_mul, show (q-1).succ = q by omega,
          show (p-1).succ = p by omega]
      omega)
  have he : (∏ p ∈ y.primeFactors, p) ≤ 4 * ∏ p ∈ y.primeFactors, (p-1) := by
    apply Nat.le_of_mul_le_mul_right _ sieve_products.2.2
    refine v.trans ?_
    rw [mul_assoc 4, mul_left_comm 4]
    exact Nat.mul_le_mul_left _ sieve_products.2.1
  have t := Nat.mul_le_mul_left (y / ∏ p ∈ y.primeFactors, p) he
  rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y), mul_left_comm _ 4,
    ← Nat.totient_eq_div_primeFactors_mul] at t
  omega

lemma geometry (k : ℕ) (hk : 1268393623316648 ≤ k) (hm : k%4 = 0) :
    let d := if k%3 = 1 then 3 else 1
    let x := if k%3 = 1 then k*(k+4) else k*(k+4)/3
    let y := x+d
    0 < x ∧ 32 ∣ x ∧ x.Coprime y ∧
    (d = 3 → ¬ 3 ∣ y) ∧ k*(k+4) = (if d = 3 then x else 3*x) ∧
    Nat.sqrt ((if d = 3 then y else 3*y)+1) - 2 = k := by
  intro d x y
  have pos : 0 < k*(k+4) := Nat.mul_pos (by omega) (by omega)
  have size := Nat.mul_le_mul_right (k+4) (show 4 ≤ k by omega)
  have pow : 32 ∣ k*(k+4) := by
    obtain ⟨i, hi⟩ : ∃ i, k = 4*i := ⟨k/4, by omega⟩
    have e : 2 ∣ i*(i+1) := by
      by_cases h : 2 ∣ i
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right (show 2 ∣ i+1 by omega) _
    obtain ⟨j, hj⟩ := e
    refine ⟨j, ?_⟩
    calc
      _ = 16*(i*(i+1)) := by rw [hi]; ring
      _ = _ := by rw [hj]; ring
  have mult : k*(k+4) = (if d = 3 then x else 3*x) := by
    unfold d x
    by_cases h : k%3 = 1
    · rw [if_pos h, if_pos h, if_pos rfl]
    rw [if_neg h, if_neg h, if_neg (by decide : (1:ℕ) ≠ 3)]
    have dv : 3 ∣ k*(k+4) := by
      rcases (show 3 ∣ k ∨ 3 ∣ k+4 by omega) with a | a
      · exact dvd_mul_of_dvd_left a _
      · exact dvd_mul_of_dvd_right a _
    omega
  have dg : d = 1 ∨ d = 3 := by unfold d; split <;> omega
  have dc : d = 3 → ¬ 3 ∣ x := by
    intro hd
    have h : k%3 = 1 := by unfold d at hd; split at hd <;> omega
    unfold x
    rw [if_pos h]
    intro hv
    rcases Nat.prime_three.dvd_mul.mp hv with u | u <;> omega
  have co : x.Coprime y := by
    unfold y
    rw [Nat.coprime_self_add_right]
    rcases dg with h | h
    · rw [h]; exact Nat.coprime_one_right _
    · rw [h]; exact (Nat.prime_three.coprime_iff_not_dvd.mpr (dc h)).symm
  have sq : (if d = 3 then y else 3*y)+1 = (k+2)*(k+2) := by
    have z : k*(k+4)+4 = (k+2)*(k+2) := by ring
    rw [← z, mult]
    unfold y
    split <;> omega
  refine ⟨?_, ?_, co, ?_, mult, ?_⟩
  · split at mult <;> omega
  · split at mult <;> omega
  · intro hd
    have := dc hd
    unfold y
    omega
  · rw [sq, Nat.sqrt_eq]; omega

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1.H1 := by
  intro small other k hk hm F x y hc h
  let d : ℕ := if k%3 = 1 then 3 else 1
  have geo : 0 < x ∧ 32 ∣ x ∧ x.Coprime y ∧
      (d = 3 → ¬ 3 ∣ y) ∧ k*(k+4) = (if d = 3 then x else 3*x) ∧
      Nat.sqrt ((if d = 3 then y else 3*y)+1) - 2 = k := geometry k hk hm
  obtain ⟨hx, h32, co, miss, mult, root⟩ := geo
  have dg : d = 1 ∨ d = 3 := by unfold d; split <;> omega
  have gap : y = x+d := rfl
  have hxy : x < y := by omega
  have hy : 0 < y := by omega
  have h2 : 2 ∣ x := by omega
  have odd : Odd y := by rw [Nat.odd_iff]; omega
  have dens : 4*y.totient < y := by
    have := even_bound x h2
    have := h.2
    omega
  have eq : x.totient = 2*y.totient := h.2
  have pp : ∀ p ∈ x.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have pq : ∀ p ∈ y.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have dis := (Nat.disjoint_primeFactors hx.ne' hy.ne').mpr co
  have two := Nat.prime_two.mem_primeFactors h2 hx.ne'
  have det := scale_gap hx hy co eq gap
  obtain ⟨ex,ey⟩ := scale_recover hx hy co eq
  by_cases c : y.primeFactors.card = 21
  · have force : ∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ y.primeFactors :=
      fun p pr lo hi => pr.mem_primeFactors (force_y odd dens c p pr lo hi) hy.ne'
    have one : d = 1 := dg.resolve_right (fun hd =>
      miss hd (force_y odd dens c 3 Nat.prime_three (by decide) (by decide)))
    have cap := cap_y odd dens c
    have big := large_x h2 hxy eq odd c
    have simple := simple_x eq hy cap big
    have t := small _ _ pp pq dis two c force cap big d one det
    dsimp only at t
    rw [← ex, ← ey, root] at t
    exact t rfl rfl h32 simple hk hm rfl mult h.1
  · have many' : 3 ∉ y.primeFactors → 140 ≤ y.primeFactors.card :=
      fun hn => many odd (fun h3 => hn (Nat.prime_three.mem_primeFactors h3 hy.ne')) dens
    have absent : d = 3 → 3 ∉ y.primeFactors :=
      fun hd h3 => miss hd (Nat.dvd_of_mem_primeFactors h3)
    have t := other _ _ pp pq dis two (by omega) many' d dg absent det
    dsimp only at t
    rw [← ex, ← ey, root] at t
    exact t rfl rfl h32 hk hm rfl mult h.1

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1
