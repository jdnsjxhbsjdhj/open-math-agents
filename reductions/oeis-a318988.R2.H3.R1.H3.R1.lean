import OMAReductions.R_oeis_a318988_R2_H3_R1

-- Reduction oeis-a318988.R2.H3.R1.H3.R1 of step oeis-a318988.R2.H3.R1.H3
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/373029
-- Given the two prime supports, the exponents are forced. The tests below
-- have no free exponents and only the other totient comparison remains.
-- Both support tests are open.

namespace OMA.R_oeis_a318988_R2_H3_R1_H3_R1

def H1 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ q ∈ Q, q.Prime ∧ 2 < q) →
    Disjoint P Q → 3 ∈ P → 2 ≤ P.card → 3 ≤ Q.card →
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    let g := Nat.gcd (2*T) V
    let a := (∏ p ∈ P, p)*(V/g)
    let b := (∏ q ∈ Q, q)*((2*T)/g)
    a.primeFactors = P → b.primeFactors = Q →
    (b = 2*a+1 ∨ b+1 = 2*a) →
    (4*a+b).totient ≠ 2*(2*b-a).totient

def H2 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ q ∈ Q, q.Prime ∧ 2 < q) →
    Disjoint P Q → 3 ∈ Q → 3 ≤ P.card → 2 ≤ Q.card →
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    let g := Nat.gcd (2*T) V
    let a := (∏ p ∈ P, p)*(V/g)
    let b := (∏ q ∈ Q, q)*((2*T)/g)
    a.primeFactors = P → b.primeFactors = Q →
    (b = 2*a+1 ∨ b+1 = 2*a) →
    (4*a+b).totient ≠ 2*(2*b-a).totient

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1 (exchange)

lemma coprime_gap {a b : ℕ} (gap : b = 2*a+1 ∨ b+1 = 2*a) : a.Coprime b := by
  let g := Nat.gcd a b
  have ha : g ∣ 2*a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hb : g ∣ b := Nat.gcd_dvd_right _ _
  apply Nat.dvd_one.mp
  rcases gap with h | h
  · rw [← show b - 2*a = 1 by omega]
    exact Nat.dvd_sub hb ha
  · rw [← show 2*a - b = 1 by omega]
    exact Nat.dvd_sub ha hb

-- Multiplicativity and cancellation transfer either comparison to the other.
lemma fold_pair {a b c d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (oa : Odd a) (ob : Odd b) (gap : b = 2*a+1 ∨ b+1 = 2*a)
    (ec : c = 4*a+b) (ed : d+a = 2*b)
    (hq : (b*c).totient = 4*(a*d).totient)
    (hl : b.totient = 2*a.totient ∨ c.totient = 2*d.totient) :
    b.totient = 2*a.totient ∧ c.totient = 2*d.totient := by
  have co := coprime_gap gap
  have ad : a.Coprime d := by
    apply Nat.coprime_add_self_right.mp
    rw [ed]
    exact oa.coprime_two_right.mul_right co
  have bc : b.Coprime c := by
    rw [ec, Nat.coprime_add_self_right, show 4 = 2*2 by rfl]
    exact (ob.coprime_two_right.mul_right ob.coprime_two_right).mul_right co.symm
  rw [totient_mul bc, totient_mul ad] at hq
  rcases hl with h | h
  · refine ⟨h, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr ha)
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rw [h] at hq
    calc
      _ = 2*a.totient*c.totient := by ring
      _ = _ := hq
      _ = _ := by ring
  · refine ⟨?_, h⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hd)
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rw [h] at hq
    calc
      _ = b.totient*(2*d.totient) := by ring
      _ = _ := hq
      _ = _ := by ring

-- k = 6a or 6a-4. Use i = a-1 in the latter branch to avoid subtraction.
lemma extract_pair (k : ℕ)
    (hk : k % 36 = 6 ∨ k % 36 = 14 ∨ k % 36 = 18 ∨ k % 36 = 26) :
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i / 3 else i)
    let u := k * (k+4) / 12
    F (k+3) = 2 * F k → Nat.totient (4*u + 1) = 4 * Nat.totient u →
    ∃ a b : ℕ, 0 < a ∧ ¬ 2 ∣ a ∧ ¬ 2 ∣ b ∧ (3 ∣ a ∨ 3 ∣ b) ∧
      (b = 2*a+1 ∨ b+1 = 2*a) ∧ b.totient = 2*a.totient ∧
      (4*a+b).totient = 2*(2*b-a).totient := by
  intro F u lin quad
  unfold F at lin
  by_cases h : k % 36 = 6 ∨ k % 36 = 18
  · let a := k/6
    have e : k = 6*a := by unfold a; omega
    have oa : Odd a := by rw [Nat.odd_iff]; unfold a; omega
    have m : 3 ∣ a ∨ 3 ∣ 2*a+1 := by unfold a; omega
    have eu : u = a*(3*a+2) := by
      unfold u
      rw [show k*(k+4) = (a*(3*a+2))*12 by rw [e]; ring, Nat.mul_div_cancel _ (by decide)]
    rw [eu, show 4*(a*(3*a+2))+1 = (2*a+1)*(6*a+1) by ring] at quad
    rw [if_pos (show 3 ∣ k+3 by omega), if_pos (show 3 ∣ k by omega),
      show (k+3)/3 = 2*a+1 by omega, show k/3 = 2*a by omega,
      totient_two_mul_of_odd oa] at lin
    have pair := fold_pair (a := a) (b := 2*a+1) (by omega) (by omega)
      oa (by rw [Nat.odd_iff]; omega) (Or.inl rfl) (by omega) (by omega) quad (Or.inl lin)
    refine ⟨a, 2*a+1, by omega, by rw [Nat.odd_iff] at oa; omega, by omega,
      m, Or.inl rfl, pair.1, ?_⟩
    rw [show 4*a+(2*a+1) = 6*a+1 by omega, show 2*(2*a+1)-a = 3*a+2 by omega]
    exact pair.2
  · let i := k/6
    have e : k = 6*i+2 := by unfold i; omega
    have oa : Odd (i+1) := by rw [Nat.odd_iff]; unfold i; omega
    have od : Odd (3*i+1) := by rw [Nat.odd_iff]; unfold i; omega
    have m : 3 ∣ i+1 ∨ 3 ∣ 2*i+1 := by unfold i; omega
    have eu : u = (i+1)*(3*i+1) := by
      unfold u
      rw [show k*(k+4) = ((i+1)*(3*i+1))*12 by rw [e]; ring, Nat.mul_div_cancel _ (by decide)]
    rw [eu, show 4*((i+1)*(3*i+1))+1 = (2*i+1)*(6*i+5) by ring] at quad
    rw [if_neg (show ¬ 3 ∣ k+3 by omega), if_neg (show ¬ 3 ∣ k by omega),
      show k+3 = 6*i+5 by omega, show k = 2*(3*i+1) by omega,
      totient_two_mul_of_odd od] at lin
    have pair := fold_pair (a := i+1) (b := 2*i+1) (by omega) (by omega)
      oa (by rw [Nat.odd_iff]; omega) (Or.inr (by omega)) (by omega) (by omega) quad (Or.inr lin)
    refine ⟨i+1, 2*i+1, by omega, by rw [Nat.odd_iff] at oa; omega, by omega,
      m, Or.inr (by omega), pair.1, ?_⟩
    rw [show 4*(i+1)+(2*i+1) = 6*i+5 by omega, show 2*(2*i+1)-(i+1) = 3*i+1 by omega]
    exact pair.2

lemma recover {a b : ℕ} (hb : 0 < b) (co : a.Coprime b)
    (eq : b.totient = 2*a.totient) :
    let P := a.primeFactors
    let Q := b.primeFactors
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    let g := Nat.gcd (2*T) V
    a = (∏ p ∈ P, p)*(V/g) ∧ b = (∏ p ∈ Q, p)*((2*T)/g) := by
  intro P Q T V g
  let A := ∏ p ∈ P, p
  let B := ∏ p ∈ Q, p
  let m := a/A
  let n := b/B
  have am : a = m*A := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd a)).symm
  have bn : b = n*B := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd b)).symm
  have cn : n.Coprime m :=
    Nat.Coprime.of_dvd (show n ∣ b from ⟨B, bn⟩) (show m ∣ a from ⟨A, am⟩) co.symm
  have ea : a.totient = m*T := Nat.totient_eq_div_primeFactors_mul a
  have eb : b.totient = n*V := Nat.totient_eq_div_primeFactors_mul b
  have cross : m*(2*T) = n*V := by
    rw [eb, ea] at eq
    rw [eq, Nat.mul_left_comm m 2 T]
  have hm : m*g = V := by
    unfold g
    rw [← Nat.gcd_mul_left, cross, Nat.mul_comm n V, Nat.mul_comm m V,
      Nat.gcd_mul_left, cn.gcd_eq_one, Nat.mul_one]
  have hn : n*g = 2*T := by
    unfold g
    rw [← Nat.gcd_mul_left, ← cross, Nat.mul_comm n (2*T), Nat.mul_comm m (2*T),
      Nat.gcd_mul_left, cn.gcd_eq_one, Nat.mul_one]
  have hg : 0 < g := by
    have hp := Nat.totient_pos.mpr hb
    by_contra h
    rw [eb, ← hm, show g = 0 by omega, Nat.mul_zero, Nat.mul_zero] at hp
    exact (Nat.lt_irrefl 0) hp
  change a = A*(V/g) ∧ b = B*((2*T)/g)
  constructor
  · rw [← hm, Nat.mul_div_cancel _ hg, Nat.mul_comm A m]
    exact am
  · rw [← hn, Nat.mul_div_cancel _ hg, Nat.mul_comm B n]
    exact bn

lemma three_bound (x : ℕ) (hx : 3 ∣ x) : 3 * x.totient ≤ 2 * x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · simp [h]
    obtain ⟨u, rfl⟩ := hx
    by_cases hu : 3 ∣ u
    · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_three hu]
      have hi := ih u (by omega) hu
      omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hu]
      have ht := Nat.totient_le u
      omega

lemma support_two {x : ℕ} (hx : 3 ∣ x) (h4 : 4 ∣ x.totient)
    (hpos : 0 < x) (odd : ¬ 2 ∣ x) : 2 ≤ x.primeFactors.card := by
  have h3 : 3 ∈ x.primeFactors := Nat.prime_three.mem_primeFactors hx hpos.ne'
  by_contra! h
  have hs : ({3} : Finset ℕ) = x.primeFactors := by
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h3)
    rw [Finset.card_singleton]
    omega
  have he := Nat.totient_mul_prod_primeFactors x
  rw [← hs, Finset.prod_singleton, Finset.prod_singleton] at he
  change x.totient * 3 = x * 2 at he
  omega

lemma support_three {y : ℕ} (h2 : ¬ 2 ∣ y) (h3 : ¬ 3 ∣ y) (hy : 0 < y)
    (h : 105*y.totient < 72*y) : 3 ≤ y.primeFactors.card := by
  let S : Finset ℕ := {5, 7}
  have large (p : ℕ) (hp : p ∈ y.primeFactors) (hn : p ∉ S) : 8 ≤ p := by
    obtain ⟨pr, hd⟩ := (Nat.mem_primeFactors_of_ne_zero hy.ne').mp hp
    have ne2 : p ≠ 2 := by rintro rfl; exact h2 hd
    have ne3 : p ≠ 3 := by rintro rfl; exact h3 hd
    by_contra! hlt
    have e : ∀ z : Fin 8, z.val.Prime → z.val ≠ 2 → z.val ≠ 3 → z.val ∈ S := by decide
    exact hn (e ⟨p, hlt⟩ pr ne2 ne3)
  by_contra! hc
  have v := exchange (fun p => p) (fun p => p-1) y.primeFactors S
    (by rw [show S.card = 2 by decide]; omega) (fun p _ => Nat.sub_le _ _) (by
      intro p hp hn q hq _
      have hp' := large p hp hn
      simp [S] at hq
      have eq : p * (q-1) + p = (p-1) * q + q := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (q-1).succ = q by omega, show (p-1).succ = p by omega]
      omega)
  rw [show (∏ p ∈ S, (p-1)) = 24 by decide, show (∏ p ∈ S, p) = 35 by decide] at v
  have e := Nat.mul_le_mul_left (y / ∏ p ∈ y.primeFactors, p) v
  rw [← mul_assoc, ← mul_assoc, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y),
    ← Nat.totient_eq_div_primeFactors_mul] at e
  omega

lemma small_check (a b : ℕ) (ha : 0 < a) (odd : ¬ 2 ∣ a)
    (gap : b = 2*a+1 ∨ b+1 = 2*a) (h3 : 3 ∣ a ∨ 3 ∣ b) (hs : a ≤ 18)
    (one : b.totient = 2*a.totient)
    (two : (4*a+b).totient = 2*(2*b-a).totient) : False := by
  have signs : b = 2*a+1 ∨ b = 2*a-1 := by omega
  have vals : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨
      a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 := by omega
  rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases signs with rfl | rfl
  -- Only (1, 3) and (3, 5) survive the divisibility test and first equality.
  all_goals first | (revert h3 one; decide) | (revert two; decide)

lemma eight {m : ℕ} (hm : ¬ 2 ∣ m) (hc : 3 ≤ m.primeFactors.card) :
    8 ∣ m.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  have a : (∏ _p ∈ m.primeFactors, (2:ℕ)) ∣ ∏ p ∈ m.primeFactors, (p-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : ¬ 2 ∣ p := fun d => hm (d.trans (Nat.dvd_of_mem_primeFactors hp))
    omega
  rw [Finset.prod_const] at a
  exact (show 2^3 ∣ 2^m.primeFactors.card from pow_dvd_pow 2 hc).trans
    (a.trans (dvd_mul_left _ _))

lemma odd_primes {m : ℕ} (hm : ¬ 2 ∣ m) :
    ∀ p ∈ m.primeFactors, p.Prime ∧ 2 < p := by
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have b := pr.two_le
  have h : p ≠ 2 := by rintro rfl; exact hm (Nat.dvd_of_mem_primeFactors hp)
  exact ⟨pr, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1.H3 := by
  intro left right k hk F u h
  obtain ⟨a, b, ha, oa, ob, div3, gap, one, two⟩ := extract_pair k hk h.1 h.2
  have hb : 0 < b := by omega
  have large : 18 < a := by
    by_contra! hs
    exact small_check a b ha oa gap div3 hs one two
  have co := coprime_gap gap
  have dis : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have d := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
    rw [co.gcd_eq_one, Nat.dvd_one] at d
    exact (Nat.prime_of_mem_primeFactors hp).ne_one d
  obtain ⟨ea, eb⟩ := recover hb co one
  rcases div3 with xa | xb
  · have x := three_bound a xa
    have cb := support_three ob (by omega) hb (by omega)
    have v := eight ob cb
    have ca := support_two xa (by omega) ha oa
    have t := left _ _ (odd_primes oa) (odd_primes ob) dis
      (Nat.prime_three.mem_primeFactors xa ha.ne') ca cb
    dsimp only at t
    rw [← ea, ← eb] at t
    exact t rfl rfl gap two
  · have x := three_bound b xb
    have ca := support_three oa (by omega) ha (by omega)
    have v := eight oa ca
    have cb := support_two xb (by omega) hb ob
    have t := right _ _ (odd_primes oa) (odd_primes ob) dis
      (Nat.prime_three.mem_primeFactors xb hb.ne') ca cb
    dsimp only at t
    rw [← ea, ← eb] at t
    exact t rfl rfl gap two

end OMA.R_oeis_a318988_R2_H3_R1_H3_R1
