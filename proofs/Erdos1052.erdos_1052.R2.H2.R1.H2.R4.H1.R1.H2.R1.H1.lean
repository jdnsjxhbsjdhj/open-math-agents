import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-
# A large prime divisor of an admissible odd exponent

Each divisor of an admissible odd exponent is 1 modulo 6. Successors of the
residual primes force a finite list of exceptions through 127. The residual
and outer Euler balances eliminate the odd exponents 7, 13, and 19 themselves.
The same successor tests exclude 7², 13², and 19², and the three primes force
incompatible values of the distinguished prime. It follows that an admissible
odd exponent has a prime divisor greater than 127.

The squarefree prime-support induction follows @lettucrisp's R4 argument.
The modular-exponentiation verifier for the Lucas certificates was adapted
from W154's Repeated53Levels and the registered level-18 catalogue.
The proof combines the residual and outer estimates developed in the
Erdős 1052 working branch by session sess-20261209-0315-6070.
-/

namespace ResidualOddChains6070

private theorem prime_product_squarefree (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  -- The prime-support induction also appears in @lettucrisp's R4 reduction.
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have px := pr x (Finset.mem_insert_self x s)
    have ps : ∀ p ∈ s, Nat.Prime p := fun p hp => pr p (Finset.mem_insert_of_mem hp)
    have cop : x.Coprime (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        px.coprime_iff_not_dvd.mpr fun h => hx (((ps p hp).dvd_iff_eq px.ne_one).mp h ▸ hp)
    exact (Nat.squarefree_mul cop).mpr ⟨px.squarefree, ih ps⟩

/-- Exactly one factor of 3 can occur in the balance. -/
private theorem nine_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (hq : q.Prime)
    (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬9 ∣ (2^a+1)*(∏ p ∈ S, (1+p)) := by
  have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have cq : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
    avoid (((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp h).symm ▸ three)
  have cop : Nat.Coprime 9 (2^b*q^j) :=
    ((show Nat.Coprime 9 2 by decide).pow_right b).mul_right ((cq.pow_left 2).pow_right j)
  rw [bal]
  intro h
  have bad := (prime_product_squarefree S pr) 3 (cop.dvd_of_dvd_mul_left h)
  exact (by decide : (3:ℕ) ≠ 1) (Nat.isUnit_iff.mp bad)

/-- A prime dividing the product of the distinct primes in S belongs to S. -/
private theorem support_mem {r : ℕ} (S : Finset ℕ) (hr : r.Prime)
    (pr : ∀ p ∈ S, p.Prime) (hrp : r ∣ ∏ p ∈ S, p) : r ∈ S := by
  obtain ⟨v,hv,dv⟩ := (hr.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hrp
  have eqn := ((pr v hv).dvd_iff_eq hr.ne_one).mp dv
  exact eqn ▸ hv

/-- An odd prime divisor of a supported successor is either q or is itself supported. -/
private theorem successor_mem_or_eq {a q j b p r : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (hp : p ∈ S) (hr : r.Prime) (r2 : r ≠ 2) (succ : r ∣ 1+p) :
    r ∈ S ∨ q = r := by
  have div := succ.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) hp)
  have all : r ∣ (2^a+1)*(∏ x ∈ S, (1+x)) := dvd_mul_of_dvd_right div _
  rw [bal] at all
  rcases hr.dvd_mul.mp all with coeff | prod
  · rcases hr.dvd_mul.mp coeff with dyadic | distinguished
    · have h := hr.dvd_of_dvd_pow dyadic
      exact False.elim (r2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm)
    · exact Or.inr ((hq.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow distinguished))
  · exact Or.inl (support_mem S hr pr prod)

/-- An odd prime 2 modulo 3 in a supported successor must be the distinguished prime. -/
private theorem successor_forces {a q j b p r : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (hp : p ∈ S) (hr : r.Prime) (r2 : r ≠ 2) (r3 : r % 3 = 2)
    (succ : r ∣ 1+p) : q = r := by
  rcases successor_mem_or_eq S hq pr bal hp hr r2 succ with mem | found
  · have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
    have next : 3 ∣ 1+r := by omega
    have full := next.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) mem)
    exact False.elim (nine_excluded S ha hq avoid pr bal (Nat.mul_dvd_mul three full))
  · exact found

/-- A factor of an odd-index component gives a supported prime. -/
private theorem seed_mem {a d p : ℕ} (S : Finset ℕ) (ha : Odd a) (hd : d ∣ a)
    (pr : ∀ p ∈ S, p.Prime) (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (hp : p.Prime) (component : p ∣ 2^d+1) : p ∈ S := by
  obtain ⟨k,hk⟩ := hd
  have oddk := (Nat.odd_mul.mp (hk ▸ ha)).2
  have lift : 2^d+1 ∣ 2^a+1 := by
    rw [hk, pow_mul]
    simpa only [one_pow] using oddk.nat_add_dvd_pow_add_pow (2^d) 1
  exact support_mem S hp pr (component.trans (lift.trans supply))

/-- The prime 43 divides the component of index 7 and 11 divides its successor. -/
private theorem seven_forces_eleven {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (hd : 7 ∣ a) : q = 11 := by
  have mem : 43 ∈ S := seed_mem S ha hd pr supply (by norm_num) (by decide)
  exact successor_forces S ha hq avoid pr bal mem (by norm_num) (by decide) (by decide) (by decide)

/-- The prime 2731 divides the component of index 13 and 683 divides its successor. -/
private theorem thirteen_forces_683 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (hd : 13 ∣ a) : q = 683 := by
  have mem : 2731 ∈ S := seed_mem S ha hd pr supply (by norm_num) (by decide)
  exact successor_forces S ha hq avoid pr bal mem (by norm_num) (by decide) (by decide) (by decide)

/-- No odd feasible exponent is a multiple of 91. -/
private theorem ninety_one_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬91 ∣ a := by
  intro hd
  have h₇ := seven_forces_eleven S ha hq avoid pr supply bal ((by decide : 7 ∣ 91).trans hd)
  have h₁₃ := thirteen_forces_683 S ha hq avoid pr supply bal ((by decide : 13 ∣ 91).trans hd)
  omega

end ResidualOddChains6070

namespace ResidualOddChains6070

private theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

private theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g fuel (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g fuel ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq

private theorem prime_715827883 : Nat.Prime 715827883 :=
  prime_of_lucas 715827883 5 8 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 151)
      · exact (by norm_num : Nat.Prime 331))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2179 : Nat.Prime 2179 :=
  prime_of_lucas 2179 7 3 [(2, 1), (3, 2), (11, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3033169 : Nat.Prime 3033169 :=
  prime_of_lucas 3033169 7 6 [(2, 4), (3, 1), (29, 1), (2179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_2179)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5419 : Nat.Prime 5419 :=
  prime_of_lucas 5419 3 4 [(2, 1), (3, 2), (7, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4363953127297 : Nat.Prime 4363953127297 :=
  prime_of_lucas 4363953127297 5 11 [(2, 7), (3, 1), (7, 2), (127, 1), (337, 1), (5419, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 127)
      · exact (by norm_num : Nat.Prime 337)
      · exact prime_5419)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1058389 : Nat.Prime 1058389 :=
  prime_of_lucas 1058389 2 6 [(2, 2), (3, 1), (89, 1), (991, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89)
      · exact (by norm_num : Nat.Prime 991))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2385608807 : Nat.Prime 2385608807 :=
  prime_of_lucas 2385608807 5 8 [(2, 1), (7, 2), (23, 1), (1058389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_1058389)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6713103182899 : Nat.Prime 6713103182899 :=
  prime_of_lucas 6713103182899 19 11 [(2, 1), (3, 1), (7, 1), (67, 1), (2385608807, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_2385608807)
    (by decide +kernel) (by decide +kernel)

private theorem thirty_one_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬31 ∣ a := by
  intro hd
  have seed : 715827883 ∈ S := seed_mem S ha hd pr supply prime_715827883 (by decide)
  have forced : q = 59 :=
    successor_forces S ha hq avoid pr bal seed (by norm_num) (by decide) (by decide) (by decide)
  have mid : 3033169 ∈ S := (successor_mem_or_eq S hq pr bal seed prime_3033169
    (by decide) (by decide)).resolve_right (by omega)
  have other : q = 5 :=
    successor_forces S ha hq avoid pr bal mid (by norm_num) (by decide) (by decide) (by decide)
  omega

private theorem forty_nine_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬49 ∣ a := by
  intro hd
  have forced := seven_forces_eleven S ha hq avoid pr supply bal ((by decide : 7 ∣ 49).trans hd)
  have seed : 4363953127297 ∈ S := seed_mem S ha hd pr supply prime_4363953127297 (by decide)
  have mid : 19 ∈ S := (successor_mem_or_eq S hq pr bal seed (by norm_num : Nat.Prime 19)
    (by decide) (by decide)).resolve_right (by omega)
  have other : q = 5 :=
    successor_forces S ha hq avoid pr bal mid (by norm_num) (by decide) (by decide) (by decide)
  omega

private theorem sixty_seven_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬67 ∣ a := by
  intro hd
  have seed : 6713103182899 ∈ S := seed_mem S ha hd pr supply prime_6713103182899 (by decide)
  have forced : q = 5 :=
    successor_forces S ha hq avoid pr bal seed (by norm_num) (by decide) (by decide) (by decide)
  have other : q = 521 :=
    successor_forces S ha hq avoid pr bal seed (by norm_num) (by decide) (by decide) (by decide)
  omega

end ResidualOddChains6070

namespace ResidualOddExponentSieve6070

private theorem prime_product_squarefree (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  -- The prime-support induction also appears in @lettucrisp's R4 reduction.
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have px := pr x (Finset.mem_insert_self x s)
    have ps : ∀ p ∈ s, Nat.Prime p := fun p hp => pr p (Finset.mem_insert_of_mem hp)
    have cop : x.Coprime (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        px.coprime_iff_not_dvd.mpr fun h => hx (((ps p hp).dvd_iff_eq px.ne_one).mp h ▸ hp)
    exact (Nat.squarefree_mul cop).mpr ⟨px.squarefree, ih ps⟩

private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

private theorem two_pow_period (k r : ℕ) :
    2^(6*k+r) % 9 = 2^r % 9 := by
  have step : Nat.ModEq 9 (2^6) 1 := by decide
  simpa only [pow_add, pow_mul, one_pow, one_mul, Nat.ModEq] using (step.pow k).mul_right (2^r)

/-- In the exact stripped balance, each divisor of an odd feasible exponent is
1 modulo 6. In particular, such exponents have only prime factors 1 modulo 6.
The result applies uniformly to all residual cardinalities. -/
private theorem divisor_one_mod_six {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (hq : q.Prime)
    (avoid : ¬ q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ∀ d : ℕ, d ∣ a → d % 6 = 1 := by
  have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have cq : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
    avoid (((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp h).symm ▸ three)
  have cop : Nat.Coprime 9 (2^b*q^j) :=
    ((show Nat.Coprime 9 2 by decide).pow_right b).mul_right ((cq.pow_left 2).pow_right j)
  have single : ¬9 ∣ (2^a+1)*(∏ p ∈ S, (1+p)) := by
    rw [bal]
    intro bad
    have repeated := cop.dvd_of_dvd_mul_left bad
    have unit := (prime_product_squarefree S pr) 3 repeated
    exact (by decide : (3:ℕ) ≠ 1) (Nat.isUnit_iff.mp unit)
  intro d hd
  have od := ha.of_dvd_nat hd
  have component : 2^d+1 ∣ 2^a+1 := by
    obtain ⟨k, hk⟩ := hd
    have ok := (Nat.odd_mul.mp (hk ▸ ha)).2
    rw [hk, pow_mul]
    simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^d) 1
  have oddmod := Nat.odd_iff.mp od
  by_contra fail
  have opts : d % 6 = 3 ∨ d % 6 = 5 := by omega
  rcases opts with d₃ | d₅
  · have e : d = 6*(d/6)+3 := by omega
    have m := two_pow_period (d/6) 3
    rw [← e] at m
    have nine : 9 ∣ 2^d+1 := by omega
    exact single (dvd_mul_of_dvd_left (nine.trans component) _)
  · have e : d = 6*(d/6)+5 := by omega
    have m := two_pow_period (d/6) 5
    rw [← e] at m
    let u := (2^d+1)/3
    have eu : 2^d+1 = 3*u := by dsimp [u]; omega
    have gu : u % 3 = 2 := by dsimp [u]; omega
    obtain ⟨p, pp, pu, pm⟩ := prime_two_mod_three gu
    have uf : u ∣ 2^d+1 := eu ▸ dvd_mul_left u 3
    have ps := pu.trans (uf.trans (component.trans supply))
    obtain ⟨v, hv, pv⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp ps
    have ev := ((pr v hv).dvd_iff_eq pp.ne_one).mp pv
    have succ : 3 ∣ 1+v := by rw [ev]; omega
    have second := succ.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hv)
    exact single (Nat.mul_dvd_mul three second)

end ResidualOddExponentSieve6070

namespace ResidualOddChains6070





private theorem prime_174763 : Nat.Prime 174763 :=
  prime_of_lucas 174763 17 5 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_43691 : Nat.Prime 43691 :=
  prime_of_lucas 43691 6 4 [(2, 1), (5, 1), (17, 1), (257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 257))
    (by decide +kernel) (by decide +kernel)

private theorem prime_116131 : Nat.Prime 116131 :=
  prime_of_lucas 116131 2 5 [(2, 1), (3, 1), (5, 1), (7, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_25781083 : Nat.Prime 25781083 :=
  prime_of_lucas 25781083 5 7 [(2, 1), (3, 1), (37, 1), (116131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact prime_116131)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8221 : Nat.Prime 8221 :=
  prime_of_lucas 8221 2 4 [(2, 2), (3, 1), (5, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_920753 : Nat.Prime 920753 :=
  prime_of_lucas 920753 3 5 [(2, 4), (7, 1), (8221, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_8221)
    (by decide +kernel) (by decide +kernel)


private theorem prime_2932031007403 : Nat.Prime 2932031007403 :=
  prime_of_lucas 2932031007403 3 11 [(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 127)
      · exact (by norm_num : Nat.Prime 337)
      · exact prime_5419)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1123 : Nat.Prime 1123 :=
  prime_of_lucas 1123 2 3 [(2, 1), (3, 1), (11, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2991673 : Nat.Prime 2991673 :=
  prime_of_lucas 2991673 7 6 [(2, 3), (3, 2), (37, 1), (1123, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact prime_1123)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8831418697 : Nat.Prime 8831418697 :=
  prime_of_lucas 8831418697 15 9 [(2, 3), (3, 2), (41, 1), (2991673, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_2991673)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1321 : Nat.Prime 1321 :=
  prime_of_lucas 1321 13 3 [(2, 3), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_768614336404564651 : Nat.Prime 768614336404564651 :=
  prime_of_lucas 768614336404564651 3 15 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 151)
      · exact (by norm_num : Nat.Prime 331)
      · exact prime_1321)
    (by decide +kernel) (by decide +kernel)

private theorem prime_20897 : Nat.Prime 20897 :=
  prime_of_lucas 20897 3 4 [(2, 5), (653, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 653))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1824726041 : Nat.Prime 1824726041 :=
  prime_of_lucas 1824726041 3 8 [(2, 3), (5, 1), (37, 1), (59, 1), (20897, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 59)
      · exact prime_20897)
    (by decide +kernel) (by decide +kernel)

private theorem prime_37171 : Nat.Prime 37171 :=
  prime_of_lucas 37171 3 4 [(2, 1), (3, 2), (5, 1), (7, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9293 : Nat.Prime 9293 :=
  prime_of_lucas 9293 2 4 [(2, 2), (23, 1), (101, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12377 : Nat.Prime 12377 :=
  prime_of_lucas 12377 6 4 [(2, 3), (7, 1), (13, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2647 : Nat.Prime 2647 :=
  prime_of_lucas 2647 3 3 [(2, 1), (3, 3), (7, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_408485041 : Nat.Prime 408485041 :=
  prime_of_lucas 408485041 14 8 [(2, 4), (3, 1), (5, 1), (643, 1), (2647, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 643)
      · exact prime_2647)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1795918038741070627 : Nat.Prime 1795918038741070627 :=
  prime_of_lucas 1795918038741070627 3 16 [(2, 1), (3, 1), (73, 1), (811, 1), (12377, 1), (408485041, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 811)
      · exact prime_12377
      · exact prime_408485041)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1553 : Nat.Prime 1553 :=
  prime_of_lucas 1553 3 3 [(2, 4), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7019 : Nat.Prime 7019 :=
  prime_of_lucas 7019 2 4 [(2, 1), (11, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_20846431 : Nat.Prime 20846431 :=
  prime_of_lucas 20846431 3 7 [(2, 1), (3, 3), (5, 1), (11, 1), (7019, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_7019)
    (by decide +kernel) (by decide +kernel)

private theorem prime_194247044059 : Nat.Prime 194247044059 :=
  prime_of_lucas 194247044059 10 10 [(2, 1), (3, 1), (1553, 1), (20846431, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1553
      · exact prime_20846431)
    (by decide +kernel) (by decide +kernel)

private theorem prime_448979509685267657 : Nat.Prime 448979509685267657 :=
  prime_of_lucas 448979509685267657 3 15 [(2, 3), (59, 2), (83, 1), (194247044059, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 83)
      · exact prime_194247044059)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1753 : Nat.Prime 1753 :=
  prime_of_lucas 1753 7 3 [(2, 3), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2731 : Nat.Prime 2731 :=
  prime_of_lucas 2731 3 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8191 : Nat.Prime 8191 :=
  prime_of_lucas 8191 17 4 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_121369 : Nat.Prime 121369 :=
  prime_of_lucas 121369 7 5 [(2, 3), (3, 1), (13, 1), (389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 389))
    (by decide +kernel) (by decide +kernel)

private theorem prime_22366891 : Nat.Prime 22366891 :=
  prime_of_lucas 22366891 3 7 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (2731, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_2731)
    (by decide +kernel) (by decide +kernel)

private theorem prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  prime_of_lucas 201487636602438195784363 3 20 [(2, 1), (3, 1), (7, 1), (79, 1), (2731, 1), (8191, 1), (121369, 1), (22366891, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 79)
      · exact prime_2731
      · exact prime_8191
      · exact prime_121369
      · exact prime_22366891)
    (by decide +kernel) (by decide +kernel)

private theorem prime_104124649 : Nat.Prime 104124649 :=
  prime_of_lucas 104124649 7 7 [(2, 3), (3, 1), (53, 1), (109, 1), (751, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 751))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3067 : Nat.Prime 3067 :=
  prime_of_lucas 3067 2 3 [(2, 1), (3, 1), (7, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_92737 : Nat.Prime 92737 :=
  prime_of_lucas 92737 5 5 [(2, 6), (3, 2), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1289 : Nat.Prime 1289 :=
  prime_of_lucas 1289 6 3 [(2, 3), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_649657 : Nat.Prime 649657 :=
  prime_of_lucas 649657 5 5 [(2, 3), (3, 2), (7, 1), (1289, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1289)
    (by decide +kernel) (by decide +kernel)

private theorem prime_699053 : Nat.Prime 699053 :=
  prime_of_lucas 699053 2 5 [(2, 2), (174763, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_174763)
    (by decide +kernel) (by decide +kernel)

private theorem prime_77158673929 : Nat.Prime 77158673929 :=
  prime_of_lucas 77158673929 11 10 [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_699053)
    (by decide +kernel) (by decide +kernel)

private theorem prime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 :=
  prime_of_lucas 56713727820156410577229101238628035243 3 32 [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 127)
      · exact (by norm_num : Nat.Prime 337)
      · exact prime_5419
      · exact prime_92737
      · exact prime_649657
      · exact prime_77158673929)
    (by decide +kernel) (by decide +kernel)

private theorem index_19_forces {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    19 ∣ a → q = 43691 := by
  intro hd
  have seed0 : 174763 ∈ S := seed_mem S ha hd pr supply prime_174763 (by decide)
  have forced0 : q = 43691 := successor_forces S ha hq avoid pr bal seed0
    prime_43691 (by decide) (by decide) (by decide)
  exact forced0

private theorem index_37_forces {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    37 ∣ a → q = 920753 := by
  intro hd
  have seed0 : 25781083 ∈ S := seed_mem S ha hd pr supply prime_25781083 (by decide)
  have forced0 : q = 920753 := successor_forces S ha hq avoid pr bal seed0
    prime_920753 (by decide) (by decide) (by decide)
  exact forced0

private theorem index_43_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬43 ∣ a := by
  intro hd
  have seed0 : 2932031007403 ∈ S := seed_mem S ha hd pr supply prime_2932031007403 (by decide)
  have forced0 : q = 83 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 83) (by decide) (by decide) (by decide)
  have member8831418697 : 8831418697 ∈ S := (successor_mem_or_eq S hq pr bal seed0 prime_8831418697
    (by decide) (by decide)).resolve_right (by omega)
  have forced1 : q = 23 := successor_forces S ha hq avoid pr bal member8831418697
    (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide)
  omega

private theorem index_61_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬61 ∣ a := by
  intro hd
  have seed0 : 768614336404564651 ∈ S := seed_mem S ha hd pr supply prime_768614336404564651 (by decide)
  have forced0 : q = 1824726041 := successor_forces S ha hq avoid pr bal seed0
    prime_1824726041 (by decide) (by decide) (by decide)
  have member37171 : 37171 ∈ S := (successor_mem_or_eq S hq pr bal seed0 prime_37171
    (by decide) (by decide)).resolve_right (by omega)
  have forced1 : q = 9293 := successor_forces S ha hq avoid pr bal member37171
    prime_9293 (by decide) (by decide) (by decide)
  omega

private theorem index_73_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬73 ∣ a := by
  intro hd
  have seed0 : 1795918038741070627 ∈ S := seed_mem S ha hd pr supply prime_1795918038741070627 (by decide)
  have forced0 : q = 448979509685267657 := successor_forces S ha hq avoid pr bal seed0
    prime_448979509685267657 (by decide) (by decide) (by decide)
  have seed1 : 1753 ∈ S := seed_mem S ha hd pr supply prime_1753 (by decide)
  have member877 : 877 ∈ S := (successor_mem_or_eq S hq pr bal seed1 (by norm_num : Nat.Prime 877)
    (by decide) (by decide)).resolve_right (by omega)
  have member439 : 439 ∈ S := (successor_mem_or_eq S hq pr bal member877 (by norm_num : Nat.Prime 439)
    (by decide) (by decide)).resolve_right (by omega)
  have forced1 : q = 5 := successor_forces S ha hq avoid pr bal member439
    (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)
  omega

private theorem index_79_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬79 ∣ a := by
  intro hd
  have seed0 : 201487636602438195784363 ∈ S := seed_mem S ha hd pr supply prime_201487636602438195784363 (by decide)
  have forced0 : q = 617 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 617) (by decide) (by decide) (by decide)
  have forced1 : q = 683 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 683) (by decide) (by decide) (by decide)
  omega

private theorem index_109_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬109 ∣ a := by
  intro hd
  have seed0 : 104124649 ∈ S := seed_mem S ha hd pr supply prime_104124649 (by decide)
  have forced0 : q = 5 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)
  have member3067 : 3067 ∈ S := (successor_mem_or_eq S hq pr bal seed0 prime_3067
    (by decide) (by decide)).resolve_right (by omega)
  have forced1 : q = 59 := successor_forces S ha hq avoid pr bal member3067
    (by norm_num : Nat.Prime 59) (by decide) (by decide) (by decide)
  omega

private theorem index_127_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) :
    ¬127 ∣ a := by
  intro hd
  have seed0 : 56713727820156410577229101238628035243 ∈ S := seed_mem S ha hd pr supply prime_56713727820156410577229101238628035243 (by decide)
  have forced0 : q = 11 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide)
  have forced1 : q = 251 := successor_forces S ha hq avoid pr bal seed0
    (by norm_num : Nat.Prime 251) (by decide) (by decide) (by decide)
  omega




private theorem support_residue {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {p : ℕ} (mem : p ∈ S) : p % 3 ≠ 2 := by
  intro bad
  have first : 3 ∣ 2^a+1 := by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1
  have next : 3 ∣ 1+p := by omega
  have second := next.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) mem)
  exact nine_excluded S ha hq avoid pr bal (Nat.mul_dvd_mul first second)

private theorem index_97_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬97 ∣ a := by
  intro hd
  have mem : 971 ∈ S := seed_mem S ha hd pr supply (by norm_num) (by decide)
  exact support_residue S ha hq avoid pr bal mem (by decide)

end ResidualOddChains6070

namespace ResidualOddChains6070

private theorem mem_of_dvd_support {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (pr : ∀ x ∈ S, x.Prime) (div : p ∣ ∏ x ∈ S, x) : p ∈ S := by
  obtain ⟨x,hx,dvd⟩ := (hp.prime.dvd_finsetProd_iff (fun y : ℕ => y)).mp div
  exact ((pr x hx).dvd_iff_eq hp.ne_one).mp dvd ▸ hx

/-- For the root 3p with p+1 = 4q, no extra odd prime can remain in S. -/
private theorem exact_two_roots {a p q b j : ℕ} (S : Finset ℕ) (hp : p.Prime)
    (hq : q.Prime) (q2 : q ≠ 2) (root : 2^a+1 = 3*p) (psucc : 1+p = 4*q)
    (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (supply : 2^a+1 ∣ ∏ x ∈ S, x)
    (balance : (2^a+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x)) :
    S = {3,p} ∧ b = 4 ∧ j = 1 := by
  classical
  have pr : ∀ x ∈ S, x.Prime := fun x mem => (points x mem).1
  have supply' : 3*p ∣ ∏ x ∈ S, x := root ▸ supply
  have mem3 := mem_of_dvd_support Nat.prime_three pr ((dvd_mul_right 3 p).trans supply')
  have memp := mem_of_dvd_support hp pr ((dvd_mul_left p 3).trans supply')
  have contained (r : ℕ) (hr : r ∈ S) : r = 3 ∨ r = p := by
    by_contra bad
    let E := S.filter fun v => v ≠ 3 ∧ v ≠ p
    have hE : E.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, fun h => bad (.inl h), fun h => bad (.inr h)⟩⟩
    let x := E.max' hE
    have xE : x ∈ E := E.max'_mem hE
    obtain ⟨xS,x3,xp⟩ := Finset.mem_filter.mp xE
    obtain ⟨px,x2,xq⟩ := points x xS
    have xd : x ∣ 2^b*q^j*(∏ y ∈ S, y) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun y : ℕ => y) xS) _
    rw [← balance, root] at xd
    rcases px.dvd_mul.mp xd with hroot | hsup
    · rcases px.dvd_mul.mp hroot with h | h
      · exact x3 ((Nat.prime_three.dvd_iff_eq px.ne_one).mp h).symm
      · exact xp ((hp.dvd_iff_eq px.ne_one).mp h).symm
    have not_four : ¬x ∣ 4 := by
      intro h
      exact x2 ((Nat.prime_two.dvd_iff_eq px.ne_one).mp
        (px.dvd_of_dvd_pow (show x ∣ 2^2 from h))).symm
    obtain ⟨v,vm,dv⟩ := (px.prime.dvd_finsetProd_iff (fun y : ℕ => 1+y)).mp hsup
    by_cases v3 : v = 3
    · subst v
      exact not_four dv
    by_cases vp : v = p
    · subst v
      rw [psucc] at dv
      rcases px.dvd_mul.mp dv with hv | hv
      · exact not_four hv
      · exact xq ((hq.dvd_iff_eq px.ne_one).mp hv).symm
    have vE : v ∈ E := Finset.mem_filter.mpr ⟨vm,v3,vp⟩
    have upper : v ≤ x := Finset.le_max' E v vE
    have lower := Nat.le_of_dvd (by omega : 0 < 1+v) dv
    have vx : v=x := by
      have xo := Nat.odd_iff.mp (px.odd_of_ne_two x2)
      have vo := Nat.odd_iff.mp ((points v vm).1.odd_of_ne_two (points v vm).2.1)
      omega
    rw [vx] at dv
    have hu : x ∣ 1 := by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub dv (dvd_refl x)
    exact px.ne_one (Nat.dvd_one.mp hu)
  have eqS : S = {3,p} := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨contained r, fun h => h.elim (fun e => e ▸ mem3) (fun e => e ▸ memp)⟩
  have diff : 3 ≠ p := by have := hq.two_le; omega
  have num : (∏ x ∈ ({3,p} : Finset ℕ), (1+x)) = 4*(4*q) := by simp [diff,psucc]
  have den : (∏ x ∈ ({3,p} : Finset ℕ), x) = 3*p := by simp [diff]
  rw [eqS,root,num,den,← Nat.mul_assoc 4 4 q] at balance
  change 3*p*(16*q) = 2^b*q^j*(3*p) at balance
  have scale := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 3) hp.pos)
    (balance.trans (Nat.mul_comm _ _))
  have e : 2^4*q^1 = 2^b*q^j := by rw [pow_one]; change 16*q = _; exact scale
  have fact := congrArg Nat.factorization e
  simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) (pow_ne_zero _ hq.ne_zero),
    Nat.prime_two.factorization_pow, hq.factorization_pow] at fact
  refine ⟨eqS, ?_, ?_⟩
  · have f := congrArg (fun v : ℕ →₀ ℕ => v 2) fact
    simpa [Finsupp.single_apply, q2, Ne.symm q2] using f.symm
  · have f := congrArg (fun v : ℕ →₀ ℕ => v q) fact
    simpa [Finsupp.single_apply, q2, Ne.symm q2] using f.symm

/-- Exact residual balance for exponent 7. -/
private theorem seven_balance_iff {q b j : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (avoid : ¬q ∣ 2^7+1) (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (supply : 2^7+1 ∣ ∏ x ∈ S, x) :
    (2^7+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x) ↔
    q = 11 ∧ S = {3,43} ∧ b = 4 ∧ j = 1 := by
  constructor
  · intro bal
    have z := seven_forces_eleven S (by decide : Odd 7) hq avoid
      (fun x hx => (points x hx).1) supply bal (dvd_refl _)
    subst q
    exact ⟨rfl, exact_two_roots S (by norm_num : Nat.Prime 43) hq (by decide)
      (by decide) (by decide) points supply bal⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

/-- Exact residual balance for exponent 13. -/
private theorem thirteen_balance_iff {q b j : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (avoid : ¬q ∣ 2^13+1) (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (supply : 2^13+1 ∣ ∏ x ∈ S, x) :
    (2^13+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x) ↔
    q = 683 ∧ S = {3,2731} ∧ b = 4 ∧ j = 1 := by
  constructor
  · intro bal
    have z := thirteen_forces_683 S (by decide : Odd 13) hq avoid
      (fun x hx => (points x hx).1) supply bal (dvd_refl _)
    subst q
    exact ⟨rfl, exact_two_roots S (by norm_num : Nat.Prime 2731) hq (by decide)
      (by decide) (by decide) points supply bal⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

end ResidualOddChains6070

namespace ResidualOddChains6070


/-- Exact residual balance for exponent 19. -/
private theorem nineteen_balance_iff {q b j : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (avoid : ¬q ∣ 2^19+1) (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (supply : 2^19+1 ∣ ∏ x ∈ S, x) :
    (2^19+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x) ↔
    q = 43691 ∧ S = {3,174763} ∧ b = 4 ∧ j = 1 := by
  constructor
  · intro bal
    have z := index_19_forces S (by decide : Odd 19) hq avoid
      (fun x hx => (points x hx).1) supply bal (dvd_refl _)
    subst q
    exact ⟨rfl, exact_two_roots S (by norm_num : Nat.Prime 174763) hq (by decide)
      (by decide) (by decide) points supply bal⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

private theorem divisors_through_127 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {d : ℕ} (hd : d ∣ a) (bound : d ≤ 127) :
    d = 1 ∨ d = 7 ∨ d = 13 ∨ d = 19 ∨ d = 37 ∨ d = 103 := by
  have residues := ResidualOddExponentSieve6070.divisor_one_mod_six S ha hq avoid pr supply bal
  have rem := residues d hd
  have not_five : ¬5 ∣ a := fun h => (by decide : 5 % 6 ≠ 1) (residues 5 h)
  have not_eleven : ¬11 ∣ a := fun h => (by decide : 11 % 6 ≠ 1) (residues 11 h)
  have fived : ¬5 ∣ d := fun h => not_five (h.trans hd)
  have elevend : ¬11 ∣ d := fun h => not_eleven (h.trans hd)
  have n31 : d ≠ 31 := by rintro rfl; exact thirty_one_excluded S ha hq avoid pr supply bal hd
  have n43 : d ≠ 43 := by rintro rfl; exact index_43_excluded S ha hq avoid pr supply bal hd
  have n49 : d ≠ 49 := by rintro rfl; exact forty_nine_excluded S ha hq avoid pr supply bal hd
  have n61 : d ≠ 61 := by rintro rfl; exact index_61_excluded S ha hq avoid pr supply bal hd
  have n67 : d ≠ 67 := by rintro rfl; exact sixty_seven_excluded S ha hq avoid pr supply bal hd
  have n73 : d ≠ 73 := by rintro rfl; exact index_73_excluded S ha hq avoid pr supply bal hd
  have n79 : d ≠ 79 := by rintro rfl; exact index_79_excluded S ha hq avoid pr supply bal hd
  have n91 : d ≠ 91 := by rintro rfl; exact ninety_one_excluded S ha hq avoid pr supply bal hd
  have n97 : d ≠ 97 := by rintro rfl; exact index_97_excluded S ha hq avoid pr supply bal hd
  have n109 : d ≠ 109 := by rintro rfl; exact index_109_excluded S ha hq avoid pr supply bal hd
  have n127 : d ≠ 127 := by rintro rfl; exact index_127_excluded S ha hq avoid pr supply bal hd
  let keep (v : Nat) : Bool := (v%6 == 1) && (v%5 != 0) && (v%11 != 0) &&
    (v != 31) && (v != 43) && (v != 49) && (v != 61) && (v != 67) && (v != 73) && (v != 79) && (v != 91) && (v != 97) && (v != 109) && (v != 127)
  have table : (List.range 128).filter keep = [1, 7, 13, 19, 37, 103] := by decide +kernel
  have f5 : d%5 ≠ 0 := fun h => fived (Nat.dvd_of_mod_eq_zero h)
  have f11 : d%11 ≠ 0 := fun h => elevend (Nat.dvd_of_mod_eq_zero h)
  have ok : keep d = true := by simp [keep, rem, f5, f11, n31, n43, n49, n61, n67, n73, n79, n91, n97, n109, n127]
  have mem := List.mem_filter.mpr (show d ∈ List.range 128 ∧ keep d = true from ⟨List.mem_range.mpr (by omega), ok⟩)
  rw [table] at mem
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem


private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

/-- Any repeated odd prime on the left of the residual balance is the distinguished prime. -/
private theorem repeated_forces {a q j b r : ℕ} (S : Finset ℕ) (hq : q.Prime) (hr : r.Prime)
    (r2 : r ≠ 2) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (repeated : r*r ∣ (2^a+1)*(∏ p ∈ S, (1+p))) : q = r := by
  by_contra diff
  have c₂ : r.Coprime 2 := hr.coprime_iff_not_dvd.mpr fun h =>
    r2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm
  have cq : r.Coprime q := hr.coprime_iff_not_dvd.mpr fun h =>
    diff ((hq.dvd_iff_eq hr.ne_one).mp h)
  have cop : (r*r).Coprime (2^b*q^j) := by
    simpa only [pow_two] using ((c₂.pow_left 2).pow_right b).mul_right ((cq.pow_left 2).pow_right j)
  rw [bal] at repeated
  have unit := (prime_product_squarefree S pr) r (cop.dvd_of_dvd_mul_left repeated)
  exact hr.ne_one (Nat.isUnit_iff.mp unit)

/-- A common odd prime divisor of successors of distinct supported primes forces q. -/
private theorem two_successors_force {a q j b r u v : ℕ} (S : Finset ℕ) (hq : q.Prime)
    (hr : r.Prime) (r2 : r ≠ 2) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (um : u ∈ S) (vm : v ∈ S) (distinct : u ≠ v) (du : r ∣ 1+u) (dv : r ∣ 1+v) : q = r := by
  have sub : ({u,v} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact um
    · exact vm
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x) sub
  simp [distinct] at div
  exact repeated_forces S hq hr r2 pr bal (dvd_mul_of_dvd_right ((Nat.mul_dvd_mul du dv).trans div) _)

private theorem index_37_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬37 ∣ a := by
  intro hd
  have qeq := index_37_forces S ha hq avoid pr supply bal hd
  have u : 1777 ∈ S := seed_mem S ha hd pr supply (by norm_num : Nat.Prime 1777) (by decide)
  have v : 25781083 ∈ S := seed_mem S ha hd pr supply (by norm_num : Nat.Prime 25781083) (by decide)
  have eq' := two_successors_force S hq (by norm_num : Nat.Prime 7) (by decide) pr bal u v (by decide) (by decide) (by decide)
  omega

private theorem index_103_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬103 ∣ a := by
  intro hd
  obtain ⟨p,hp,dp,rem⟩ := prime_two_mod_three (n := 415141630193) (by decide)
  have root : 415141630193 ∣ 2^103+1 := by decide
  have mem := seed_mem S ha hd pr supply hp (dp.trans root)
  exact support_residue S ha hq avoid pr bal mem rem

private theorem sharp_divisors_through_127 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬ q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    {d : ℕ} (hd : d ∣ a) (bound : d ≤ 127) : d = 1 ∨ d = 7 ∨ d = 13 ∨ d = 19 := by
  have table := divisors_through_127 S ha hq avoid pr supply bal hd bound
  have x : d ≠ 37 := by rintro rfl; exact index_37_excluded S ha hq avoid pr supply bal hd
  have y : d ≠ 103 := by rintro rfl; exact index_103_excluded S ha hq avoid pr supply bal hd
  rcases table with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact (x h).elim
  · exact (y h).elim

private theorem classify_odd_through_127 {a q b j : ℕ} (S : Finset ℕ) (ha : Odd a)
    (lower : 5 ≤ a) (upper : a ≤ 127) (hq : q.Prime) (avoid : ¬ q ∣ 2^a+1)
    (points : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q) (supply : 2^a+1 ∣ ∏ x ∈ S, x) :
    (2^a+1)*(∏ x ∈ S, (1+x)) = 2^b*q^j*(∏ x ∈ S, x) ↔
    b = 4 ∧ j = 1 ∧ ((a = 7 ∧ q = 11 ∧ S = {3,43}) ∨
      (a = 13 ∧ q = 683 ∧ S = {3,2731}) ∨ (a = 19 ∧ q = 43691 ∧ S = {3,174763})) := by
  constructor
  · intro bal
    have list := sharp_divisors_through_127 S ha hq avoid (fun p hp => (points p hp).1)
      supply bal (dvd_refl a) upper
    rcases list with one | rfl | rfl | rfl
    · omega
    · obtain ⟨qd,st,eb,ej⟩ := (seven_balance_iff S hq avoid points supply).mp bal
      exact ⟨eb,ej,Or.inl ⟨rfl,qd,st⟩⟩
    · obtain ⟨qd,st,eb,ej⟩ := (thirteen_balance_iff S hq avoid points supply).mp bal
      exact ⟨eb,ej,Or.inr (Or.inl ⟨rfl,qd,st⟩)⟩
    · obtain ⟨qd,st,eb,ej⟩ := (nineteen_balance_iff S hq avoid points supply).mp bal
      exact ⟨eb,ej,Or.inr (Or.inr ⟨rfl,qd,st⟩)⟩
  · rintro ⟨rfl,rfl,h⟩
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num


/-- Specialization to the verbatim inner hypotheses of the registered R4.H1 branch.
The valuations, distinguished prime, and the complete residual support are explicit. -/
private theorem registered_odd_cases_through_127 {a q k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (ha : Odd a) (upper : a ≤ 127)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      (∀ r ∈ T, ¬ r ∣ 2^a+1))
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S, p) ∧ (q^j ∣ ∏ p ∈ S, (1+p)) ∧
      (2^a+1)*(∏ p ∈ S, (1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S, p)) :
    (a=7 ∧ q=11 ∧ a+1-k₀=4 ∧ k₀=4 ∧ j=1 ∧ S={3,43}) ∨
    (a=13 ∧ q=683 ∧ a+1-k₀=4 ∧ k₀=10 ∧ j=1 ∧ S={3,2731}) ∨
    (a=19 ∧ q=43691 ∧ a+1-k₀=4 ∧ k₀=16 ∧ j=1 ∧ S={3,174763}) := by
  obtain ⟨low,cap,avoid,_,_⟩ := eligible
  obtain ⟨_,_,points,supply,_,bal⟩ := admissible
  have pr : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q :=
    fun x h => ⟨(points x h).1,(points x h).2.1,(points x h).2.2.1⟩
  obtain ⟨bval,jval,alts⟩ := (classify_odd_through_127 S ha low upper hq avoid pr supply).mp bal
  rcases alts with ⟨rfl,qval,sval⟩ | ⟨rfl,qval,sval⟩ | ⟨rfl,qval,sval⟩
  · exact Or.inl ⟨rfl,qval,bval,by omega,jval,sval⟩
  · exact Or.inr (Or.inl ⟨rfl,qval,bval,by omega,jval,sval⟩)
  · exact Or.inr (Or.inr ⟨rfl,qval,bval,by omega,jval,sval⟩)

end ResidualOddChains6070

namespace ResidualEulerExtremum6070

/-- A set of at most as many elements as F has no larger product if
all its extra factors are below a threshold and all missing factors of F
are above that threshold. -/
private theorem extremal_product (T F : Finset ℕ) (f : ℕ → ℚ) (z : ℚ) (hz : 1 ≤ z)
    (nonneg : ∀ p, 0 ≤ f p) (size : T.card ≤ F.card)
    (upper : ∀ p ∈ T, p ∉ F → f p ≤ z) (lower : ∀ p ∈ F, z ≤ f p) :
    (∏ p ∈ T, f p) ≤ ∏ p ∈ F, f p := by
  let I := T ∩ F
  have iT : I ⊆ T := Finset.inter_subset_left
  have iF : I ⊆ F := Finset.inter_subset_right
  have count : (T \ I).card ≤ (F \ I).card := by
    rw [Finset.card_sdiff_of_subset iT, Finset.card_sdiff_of_subset iF]
    omega
  have product : (∏ p ∈ T \ I, f p) ≤ ∏ p ∈ F \ I, f p := by
    calc
      _ ≤ ∏ _p ∈ T \ I, z := by
        apply Finset.prod_le_prod (fun p _ => nonneg p)
        intro p hp
        obtain ⟨mem,notI⟩ := Finset.mem_sdiff.mp hp
        exact upper p mem (fun h => notI (Finset.mem_inter.mpr ⟨mem,h⟩))
      _ = z^(T \ I).card := by simp
      _ ≤ z^(F \ I).card := pow_le_pow_right₀ hz count
      _ = ∏ _p ∈ F \ I, z := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => le_trans (by decide : (0:ℚ)≤1) hz)
        fun p hp => lower p ((Finset.mem_sdiff.mp hp).1)
  rw [← Finset.prod_sdiff iT, ← Finset.prod_sdiff iF]
  exact mul_le_mul_of_nonneg_right product (Finset.prod_nonneg (fun p _ => nonneg p))

private def factor (p : ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)

private def smallPrimes : Finset ℕ := {7,13,31,37,43,61,67,73,79,97,103,109,127,139,151}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem small_prime_list :
    ∀ p : Fin 152, p.val.Prime → p.val ≠ 3 → p.val ≠ 19 →
      p.val % 3 ≠ 2 → p.val ∈ smallPrimes := by decide

/-- At most fifteen eligible primes have Euler ratio strictly below 149/100. -/
private theorem fifteen_prime_ratio (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime)
    (res : ∀ p ∈ T, p ≠ 3 ∧ p ≠ 19 ∧ p%3 ≠ 2) (size : T.card ≤ 15) :
    (∏ p ∈ T, factor p) < 149/100 := by
  have exactCard : smallPrimes.card = 15 := by decide
  have all : ∀ p ∈ smallPrimes, 0 < p ∧ p ≤ 151 := by decide
  have bound := extremal_product T smallPrimes factor (152/151) (by norm_num)
    (fun p => by unfold factor; positivity) (by omega) (by
      intro p hp missing
      obtain ⟨p3,p19,pm⟩ := res p hp
      have high : 151 < p := by
        by_contra! lo
        exact missing (small_prime_list ⟨p,by omega⟩ (pr p hp) p3 p19 pm)
      unfold factor
      have pos : (0:ℚ)<p := by exact_mod_cast (pr p hp).pos
      rw [div_le_div_iff₀ pos (by norm_num)]
      have high' : (151:ℚ) ≤ p := by exact_mod_cast (show 151 ≤ p by omega)
      linarith) (by
      intro p hp
      obtain ⟨pp,small⟩ := all p hp
      have pos : (0:ℚ)<p := by exact_mod_cast pp
      have small' : (p:ℚ) ≤ 151 := by exact_mod_cast small
      unfold factor
      rw [div_le_div_iff₀ (by norm_num) pos]
      linarith)
  apply lt_of_le_of_lt bound
  norm_num [smallPrimes, factor, Finset.prod_insert]

end ResidualEulerExtremum6070

namespace ResidualOuterSupport6070

/-- A missing odd prime other than q cannot divide any successor in T. -/
private theorem no_successor {q j k B r : ℕ} (T : Finset ℕ) (hq : q.Prime) (hr : r.Prime)
    (neTwo : r ≠ 2) (neQ : r ≠ q) (miss : r ∉ T) (pr : ∀ p ∈ T, p.Prime)
    (bal : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^B*q^k*∏ p ∈ T, p) :
    ∀ p ∈ T, ¬r ∣ 1+p := by
  intro p mem dvd
  have h₁ := dvd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) mem)
  have h₂ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₁ (1+q^k)) (q^j)
  rw [bal] at h₂
  have cq := (Nat.coprime_primes hr hq).mpr neQ
  have ct := (Nat.coprime_primes hr Nat.prime_two).mpr neTwo
  have div := ((ct.pow_right B).mul_right (cq.pow_right k)).dvd_of_dvd_mul_left h₂
  obtain ⟨v, hv, hrv⟩ := (hr.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp div
  exact miss (((pr v hv).dvd_iff_eq hr.ne_one).mp hrv ▸ hv)

/-- Missing 3 rules out every prime 2 modulo 3 among the preserved support.
Missing 5 then rules out 19 by its successor 20. -/
private theorem outer_residues {q j k B : ℕ} (T : Finset ℕ) (hq : q.Prime)
    (q3 : 3 ≠ q) (q5 : 5 ≠ q) (three : 3 ∉ T) (pr : ∀ p ∈ T, p.Prime)
    (bal : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^B*q^k*∏ p ∈ T, p) :
    ∀ p ∈ T, p ≠ 3 ∧ p ≠ 19 ∧ p % 3 ≠ 2 := by
  have threeFree := no_successor (r:=3) T hq Nat.prime_three (by decide) q3 three pr bal
  have five : 5 ∉ T := fun h => threeFree 5 h (by decide)
  have fiveFree := no_successor (r:=5) T hq (by decide) (by decide) q5 five pr bal
  have nineteen : 19 ∉ T := fun h => fiveFree 19 h (by decide)
  intro p hp
  refine ⟨fun e => three (e ▸ hp), fun e => nineteen (e ▸ hp), ?_⟩
  intro m
  exact threeFree p hp (by omega)

/-- For q = 683 the only preserved primes below 31 are 7 and 13. -/
private theorem exceptional_683_support {j k B : ℕ} (T : Finset ℕ) (three : 3 ∉ T)
    (pr : ∀ p ∈ T, p.Prime)
    (bal : 683^j*((1+683^k)*∏ p ∈ T, (1+p)) = 2^B*683^k*∏ p ∈ T, p) :
    ∀ p ∈ T, p=7 ∨ p=13 ∨ 31≤p := by
  have h := outer_residues T (by norm_num1) (by decide) (by decide) three pr bal
  have checked : ∀ n : Fin 31, n.val.Prime → n.val ≠ 3 → n.val ≠ 19 →
      n.val % 3 ≠ 2 → n.val = 7 ∨ n.val = 13 := by decide
  intro p hp
  by_cases large : 31 ≤ p
  · exact Or.inr (Or.inr large)
  obtain ⟨p3,p19,mod⟩ := h p hp
  rcases checked ⟨p,by omega⟩ (pr p hp) p3 p19 mod with seven | thirteen
  · exact Or.inl seven
  · exact Or.inr (Or.inl thirteen)

end ResidualOuterSupport6070

namespace ResidualNineteenOuter6070

open ResidualEulerExtremum6070

private theorem core_43691_impossible (T : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (pr : ∀ p ∈ T, p.Prime) (three : 3 ∉ T) (size : T.card ≤ 15)
    (bal : 43691*((1+43691^k)*∏ p ∈ T, (1+p)) = 65536*43691^k*∏ p ∈ T, p) : False := by
  have hq : Nat.Prime 43691 := by norm_num1
  have inner := ResidualOuterSupport6070.outer_residues (j:=1) (k:=k) (B:=16)
    T hq (by decide) (by decide) three pr (by simpa using bal)
  have ratio := fifteen_prime_ratio T pr inner size
  have value : (∏ p ∈ T, factor p) =
      ((∏ p ∈ T, (1+p) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ) := by
    simp [factor, Finset.prod_div_distrib, Nat.cast_prod, add_comm]
  rw [value] at ratio
  have dp : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (pr p hp).pos)
  have dp' : (0:ℚ) < (∏ p ∈ T, p : ℕ) := by exact_mod_cast dp
  rw [div_lt_div_iff₀ dp' (by norm_num)] at ratio
  have bound : 100*(∏ p ∈ T,(1+p)) ≤ 149*∏ p ∈ T,p := by
    rw [Nat.mul_comm 100]
    exact_mod_cast le_of_lt ratio
  have ineq : (100*(65536*43691^k))*(∏ p ∈ T,p) ≤
      (149*(43691*(1+43691^k)))*(∏ p ∈ T,p) := by
    calc
      _ = 100*(65536*43691^k*∏ p ∈ T,p) := by ac_rfl
      _ = 100*(43691*((1+43691^k)*∏ p ∈ T,(1+p))) := by rw [bal]
      _ = (43691*(1+43691^k))*(100*∏ p ∈ T,(1+p)) := by ac_rfl
      _ ≤ (43691*(1+43691^k))*(149*∏ p ∈ T,p) := Nat.mul_le_mul_left _ bound
      _ = _ := by ac_rfl
  have impossible := Nat.le_of_mul_le_mul_right ineq dp
  have low : 43691^2 ≤ 43691^k := Nat.pow_le_pow_of_le (by decide) hk
  omega

end ResidualNineteenOuter6070

namespace ResidualSevenRatio6070

private theorem small_primes {p : ℕ} (hp : p.Prime) (hlt : p < 11) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have checked : ∀ i : Fin 11, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
  exact checked ⟨p, hlt⟩ hp

private theorem product_above_eleven (T : Finset ℕ) (h : ∀ p ∈ T, 11 ≤ p) :
    11 ^ T.card * (∏ p ∈ T, (1 + p)) ≤ 12 ^ T.card * ∏ p ∈ T, p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    have localFactor : 11 * (1 + p) ≤ 12 * p := by
      have := h p (Finset.mem_insert_self _ _)
      omega
    have rest := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, Finset.prod_insert hps,
      Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (11 * (1+p)) * (11 ^ S.card * ∏ q ∈ S, (1+q)) := by ac_rfl
      _ ≤ (12 * p) * (12 ^ S.card * ∏ q ∈ S, q) := Nat.mul_le_mul localFactor rest
      _ = _ := by ac_rfl

private theorem product_of_two_large (T : Finset ℕ) (size : T.card ≤ 2)
    (h : ∀ p ∈ T, 11 ≤ p) :
    121 * (∏ p ∈ T, (1+p)) ≤ 144 * ∏ p ∈ T, p := by
  have scaled := product_above_eleven T h
  have cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases cases with z | o | t
  · rw [z] at scaled
    change 1 * (∏ p ∈ T, (1+p)) ≤ 1 * ∏ p ∈ T, p at scaled
    omega
  · rw [o] at scaled
    change 11 * (∏ p ∈ T, (1+p)) ≤ 12 * ∏ p ∈ T, p at scaled
    omega
  · rw [t] at scaled
    exact scaled

/-- Upper bound for three distinct odd prime Euler factors away from 3,
when the presence of 7 forces the support to be its singleton. -/
private theorem small_prime_product_ratio (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hcard : T.card ≤ 3)
    (hseven : 7 ∈ T → T = {7}) :
    605 * (∏ p ∈ T, (1+p)) ≤ 864 * ∏ p ∈ T, p := by
  by_cases seven : 7 ∈ T
  · rw [hseven seven]
    decide
  by_cases nonempty : T.Nonempty
  · have peel (p : ℕ) (pm : p ∈ T) (five : ∀ q ∈ T.erase p, q ≠ 5) :
        605 * (∏ q ∈ T, (1+q)) ≤ 864 * ∏ q ∈ T, q := by
      have p5 : 5 ≤ p := by
        obtain ⟨prime, h2, h3⟩ := hp p pm
        by_contra! tiny
        have := small_primes prime (by omega)
        omega
      have big (q : ℕ) (hq : q ∈ T.erase p) : 11 ≤ q := by
        have qm := Finset.mem_of_mem_erase hq
        obtain ⟨prime, h2, h3⟩ := hp q qm
        have h5 := five q hq
        have h7 : q ≠ 7 := fun eqn => seven (eqn ▸ qm)
        by_contra! tiny
        have := small_primes prime tiny
        omega
      have small : (T.erase p).card ≤ 2 := by
        rw [Finset.card_erase_of_mem pm]
        omega
      have tailBound := product_of_two_large (T.erase p) small big
      have firstBound : 5 * (1+p) ≤ 6 * p := by omega
      have build := Nat.mul_le_mul firstBound tailBound
      rw [← Finset.insert_erase pm]
      rw [Finset.prod_insert (Finset.notMem_erase _ _), Finset.prod_insert (Finset.notMem_erase _ _)]
      calc
        _ = (5 * (1+p)) * (121 * ∏ q ∈ T.erase p, (1+q)) := by
          change (5*121) * _ = _
          ac_rfl
        _ ≤ (6 * p) * (144 * ∏ q ∈ T.erase p, q) := build
        _ = _ := by
          change _ = (6*144) * _
          ac_rfl
    by_cases five : 5 ∈ T
    · exact peel 5 five (fun q hq => (Finset.mem_erase.mp hq).1)
    · obtain ⟨p, hp⟩ := nonempty
      exact peel p hp (fun q hq eqn => five (eqn ▸ Finset.mem_of_mem_erase hq))
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    decide


/-- The outer equation with exceptional prime 11, multiplicity 1 and
binary budget 4 is incompatible with the bounded auxiliary support. -/
private theorem eleven_core_impossible (k : ℕ) (T : Finset ℕ) (hk : 2 ≤ k)
    (hp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hcard : T.card ≤ 3)
    (hseven : 7 ∈ T → T = {7})
    (balance : 11 * ((1 + 11^k) * ∏ p ∈ T, (1+p)) =
      16 * 11^k * ∏ p ∈ T, p) : False := by
  let x := 11 ^ k
  let A := ∏ p ∈ T, (1+p)
  let B := ∏ p ∈ T, p
  change 11 * ((1+x) * A) = 16 * x * B at balance
  have ratio : 605 * A ≤ 864 * B := small_prime_product_ratio T hp hcard hseven
  have pos : 0 < B := Finset.prod_induction (s := T) (fun p : ℕ => p)
    (fun n => 0 < n) (fun _ _ => Nat.mul_pos) (by decide) (fun p pm => (hp p pm).1.pos)
  have mulBound : (9680 * x) * B ≤ (9504 * (1+x)) * B := calc
    _ = 605 * (16 * x * B) := by change ((605*16)*x)*B = _; ac_rfl
    _ = 605 * (11 * ((1+x) * A)) := by rw [balance]
    _ = (11 * (1+x)) * (605 * A) := by ac_rfl
    _ ≤ (11 * (1+x)) * (864 * B) := Nat.mul_le_mul_left _ ratio
    _ = _ := by change _ = ((11*864)*(1+x))*B; ac_rfl
  have ub := Nat.le_of_mul_le_mul_right mulBound pos
  have lb : 121 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 11) hk
  omega

end ResidualSevenRatio6070

namespace ResidualThirteenRatio6070

private theorem large_prime_product (T : Finset ℕ) (h : ∀ p ∈ T, 31 ≤ p) :
    31 ^ T.card * (∏ p ∈ T, (1+p)) ≤ 32 ^ T.card * ∏ p ∈ T, p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    have localFactor : 31 * (1+p) ≤ 32 * p := by
      have := h p (Finset.mem_insert_self _ _)
      omega
    have rest := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, Finset.prod_insert hps,
      Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (31 * (1+p)) * (31 ^ S.card * ∏ q ∈ S, (1+q)) := by ac_rfl
      _ ≤ (32 * p) * (32 ^ S.card * ∏ q ∈ S, q) := Nat.mul_le_mul localFactor rest
      _ = _ := by ac_rfl

private theorem large_prime_budget (T : Finset ℕ) (m : ℕ) (card : T.card ≤ m)
    (h : ∀ p ∈ T, 31 ≤ p) :
    31 ^ m * (∏ p ∈ T, (1+p)) ≤ 32 ^ m * ∏ p ∈ T, p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le card
  rw [Nat.pow_add, Nat.pow_add]
  calc
    _ = 31 ^ d * (31 ^ T.card * ∏ p ∈ T, (1+p)) := by ac_rfl
    _ ≤ 32 ^ d * (32 ^ T.card * ∏ p ∈ T, p) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 31 ≤ 32) _) (large_prime_product T h)
    _ = _ := by ac_rfl

private theorem restore_factor (T : Finset ℕ) (c D N : ℕ)
    (tail : D * (∏ p ∈ T.erase c, (1+p)) ≤ N * ∏ p ∈ T.erase c, p) :
    (c * D) * (∏ p ∈ T, (1+p)) ≤ ((1+c) * N) * ∏ p ∈ T, p := by
  by_cases hc : c ∈ T
  · rw [← Finset.insert_erase hc]
    rw [Finset.prod_insert (Finset.notMem_erase _ _), Finset.prod_insert (Finset.notMem_erase _ _)]
    calc
      _ = (c*(1+c)) * (D * ∏ p ∈ T.erase c, (1+p)) := by ac_rfl
      _ ≤ (c*(1+c)) * (N * ∏ p ∈ T.erase c, p) := Nat.mul_le_mul_left _ tail
      _ = _ := by ac_rfl
  · rw [Finset.erase_eq_of_notMem hc] at tail
    calc
      _ = c * (D * ∏ p ∈ T, (1+p)) := by ac_rfl
      _ ≤ (1+c) * (N * ∏ p ∈ T, p) := Nat.mul_le_mul (by omega) tail
      _ = _ := by ac_rfl

private theorem compare_ratios {A B D N : ℕ} (ratio : D*A ≤ N*B) (positive : 0 < D)
    (bound : 100*N ≤ 149*D) : 100*A ≤ 149*B := by
  apply Nat.le_of_mul_le_mul_left (c := D) _ positive
  calc
    _ = 100 * (D*A) := by ac_rfl
    _ ≤ 100 * (N*B) := Nat.mul_le_mul_left _ ratio
    _ = (100*N)*B := by ac_rfl
    _ ≤ (149*D)*B := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

/-- The product ratio is at most 149/100. The only eligible primes below 31
are 7 and 13, and the factor 8 at prime 7 reduces the remaining binary budget. -/
private theorem small_prime_product_ratio (T : Finset ℕ)
    (factors : ∀ p ∈ T, p = 7 ∨ p = 13 ∨ 31 ≤ p)
    (hcard : T.card ≤ 9) (hseven : 7 ∈ T → (T.erase 7).card ≤ 6) :
    100 * (∏ p ∈ T, (1+p)) ≤ 149 * ∏ p ∈ T, p := by
  by_cases seven : 7 ∈ T
  · let S := T.erase 7
    have size : (S.erase 13).card ≤ 6 := Finset.card_erase_le.trans (hseven seven)
    have big (p : ℕ) (hm : p ∈ S.erase 13) : 31 ≤ p := by
      obtain ⟨h13, hS⟩ := Finset.mem_erase.mp hm
      obtain ⟨h7, hT⟩ := Finset.mem_erase.mp hS
      rcases factors p hT with eq7 | eq13 | bound
      · contradiction
      · contradiction
      · exact bound
    have rest := large_prime_budget (S.erase 13) 6 size big
    have full := restore_factor T 7 _ _ (restore_factor S 13 _ _ rest)
    exact compare_ratios full (by decide) (by decide)
  · have size : (T.erase 13).card ≤ 9 := Finset.card_erase_le.trans hcard
    have big (p : ℕ) (hm : p ∈ T.erase 13) : 31 ≤ p := by
      obtain ⟨h13, hT⟩ := Finset.mem_erase.mp hm
      rcases factors p hT with rfl | eq13 | bound
      · exact False.elim (seven hT)
      · contradiction
      · exact bound
    have rest := large_prime_budget (T.erase 13) 9 size big
    exact compare_ratios (restore_factor T 13 _ _ rest) (by decide) (by decide)

/-- The exact exceptional-prime equation at exponent 13 is impossible. -/
private theorem core_683_impossible (k : ℕ) (T : Finset ℕ) (hk : 2 ≤ k)
    (factors : ∀ p ∈ T, p = 7 ∨ p = 13 ∨ 31 ≤ p)
    (hcard : T.card ≤ 9) (hseven : 7 ∈ T → (T.erase 7).card ≤ 6)
    (balance : 683 * ((1 + 683^k) * ∏ p ∈ T, (1+p)) =
      1024 * 683^k * ∏ p ∈ T, p) : False := by
  let x := 683 ^ k
  let A := ∏ p ∈ T, (1+p)
  let B := ∏ p ∈ T, p
  change 683 * ((1+x)*A) = 1024*x*B at balance
  have ratio : 100*A ≤ 149*B := small_prime_product_ratio T factors hcard hseven
  have pos : 0 < B := Finset.prod_induction (s := T) (fun p : ℕ => p)
    (fun n => 0 < n) (fun _ _ => Nat.mul_pos) (by decide) (fun p hp => by
      have := factors p hp
      omega)
  have mulBound : (102400*x)*B ≤ (101767*(1+x))*B := calc
    _ = 100 * (1024*x*B) := by change ((100*1024)*x)*B = _; ac_rfl
    _ = 100 * (683*((1+x)*A)) := by rw [balance]
    _ = (683*(1+x))*(100*A) := by ac_rfl
    _ ≤ (683*(1+x))*(149*B) := Nat.mul_le_mul_left _ ratio
    _ = _ := by change _ = ((149*683)*(1+x))*B; ac_rfl
  have ub := Nat.le_of_mul_le_mul_right mulBound pos
  have lb : 466489 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 683) hk
  omega

end ResidualThirteenRatio6070

namespace SevenBudget

/-- The balance has four factors of two on the right. One is already used by
`1 + 11^k`. The factor `1 + 7` uses all three remaining factors of two. -/
private theorem support_bound (T : Finset ℕ) (k : ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2)
    (balance : 11 * ((1 + 11 ^ k) * ∏ p ∈ T, (1 + p)) =
      16 * 11 ^ k * ∏ p ∈ T, p) :
    T.card ≤ 3 ∧ (7 ∈ T → T = {7}) := by
  have odd_mem (p : ℕ) (hp : p ∈ T) : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have two_mem (p : ℕ) (hp : p ∈ T) : 2 ∣ 1 + p := by
    obtain ⟨b, hb⟩ := odd_mem p hp
    omega
  have eleven : Odd (11 : ℕ) := ⟨5, rfl⟩
  have core : 2 ∣ 1 + 11 ^ k := by
    obtain ⟨b, hb⟩ := eleven.pow (n := k)
    omega
  have product : Odd (∏ p ∈ T, p) :=
    Finset.prod_induction (fun x : ℕ => x) (fun x : ℕ => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one odd_mem
  have rhsOdd : Odd (11 ^ k * ∏ p ∈ T, p) := eleven.pow.mul product
  have budget : ¬ 16 ∣ ∏ p ∈ T, (1 + p) := by
    intro hover
    have even32 : 32 ∣ (1 + 11 ^ k) * ∏ p ∈ T, (1 + p) := Nat.mul_dvd_mul core hover
    have h : 32 ∣ 11 * ((1 + 11 ^ k) * ∏ p ∈ T, (1 + p)) := dvd_mul_of_dvd_right even32 11
    rw [balance, Nat.mul_assoc] at h
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := rhsOdd
    omega
  constructor
  · by_contra many
    have units : 2 ^ T.card ∣ ∏ p ∈ T, (1 + p) := by
      simpa using Finset.prod_dvd_prod_of_dvd (s := T) (fun _ : ℕ => 2) (fun p => 1 + p) two_mem
    have enough : 2 ^ 4 ∣ 2 ^ T.card := pow_dvd_pow 2 (by omega)
    exact budget (enough.trans units)
  · intro hseven
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      by_contra hne
      have sub : ({7, q} : Finset ℕ) ⊆ T := by
        simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hseven hq
      have factor : 8 * (1 + q) ∣ ∏ p ∈ T, (1 + p) := by
        simpa [Ne.symm hne] using
          Finset.prod_dvd_prod_of_subset ({7, q} : Finset ℕ) T (fun p => 1 + p) sub
      exact budget ((Nat.mul_dvd_mul_left 8 (two_mem q hq)).trans factor)
    · rintro rfl
      exact hseven


/-- Seven cannot occur: the only possible support containing it forces
`3 * 11^k = 11`. -/
private theorem seven_not_mem (T : Finset ℕ) (k : ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2)
    (balance : 11 * ((1 + 11 ^ k) * ∏ p ∈ T, (1 + p)) =
      16 * 11 ^ k * ∏ p ∈ T, p) : 7 ∉ T := by
  intro hseven
  have one := (support_bound T k hT balance).2 hseven
  rw [one] at balance
  simp only [Finset.prod_singleton] at balance
  omega

end SevenBudget

namespace SevenBudget

private theorem le_of_pow_dvd_odd_mul (m n x : ℕ) (hx : Odd x)
    (h : 2 ^ m ∣ 2 ^ n * x) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases n with
    | zero =>
      have ht : 2 ∣ 2 ^ (m + 1) := by
        rw [pow_succ]
        exact dvd_mul_left _ _
      have impossible := ht.trans h
      simp only [pow_zero, one_mul] at impossible
      obtain ⟨a, ha⟩ := hx
      omega
    | succ n =>
      apply Nat.succ_le_succ
      apply ih
      rw [pow_succ', pow_succ', Nat.mul_assoc] at h
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h

/-- An arbitrary odd base leaves exactly `k₀` factors of two on the right.
Each support prime contributes at least one; seven contributes three. -/
private theorem dyadic_support_bound (T : Finset ℕ) (q k j k₀ : ℕ) (hq : Odd q)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2)
    (balance : q ^ j * ((1 + q ^ k) * ∏ p ∈ T, (1 + p)) =
      2 ^ k₀ * q ^ k * ∏ p ∈ T, p) :
    T.card + 1 ≤ k₀ ∧ (7 ∈ T → (T.erase 7).card + 4 ≤ k₀) := by
  have odd_mem (p : ℕ) (hp : p ∈ T) : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
  have support (U : Finset ℕ) (sub : U ⊆ T) : 2 ^ U.card ∣ ∏ p ∈ U, (1 + p) := by
    have even_mem (p : ℕ) (hp : p ∈ U) : 2 ∣ 1 + p := by
      obtain ⟨a, ha⟩ := odd_mem p (sub hp)
      omega
    simpa using Finset.prod_dvd_prod_of_dvd (s := U) (fun _ : ℕ => 2) (fun p => 1+p) even_mem
  have core : 2 ∣ 1 + q ^ k := by
    obtain ⟨a, ha⟩ := hq.pow (n := k)
    omega
  have odd_product : Odd (∏ p ∈ T, p) :=
    Finset.prod_induction (fun x : ℕ => x) (fun x : ℕ => Odd x)
      (fun _ _ ha hb => ha.mul hb) odd_one odd_mem
  have bound (n : ℕ) (hs : 2 ^ n ∣ ∏ p ∈ T, (1 + p)) : n + 1 ≤ k₀ := by
    have hc : 2 ^ (n + 1) ∣ (1 + q ^ k) * ∏ p ∈ T, (1 + p) := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul core hs
    have whole := dvd_mul_of_dvd_right hc (q ^ j)
    rw [balance, Nat.mul_assoc] at whole
    exact le_of_pow_dvd_odd_mul _ _ _ (hq.pow.mul odd_product) whole
  refine ⟨bound _ (support T (fun _ h => h)), ?_⟩
  intro hseven
  apply bound ((T.erase 7).card + 3)
  have he := support (T.erase 7) (Finset.erase_subset _ _)
  rw [pow_add, Nat.mul_comm (2 ^ (T.erase 7).card), ← Finset.mul_prod_erase T (fun p => 1 + p) hseven]
  exact Nat.mul_dvd_mul_left 8 he

end SevenBudget

namespace ResidualOddGap6070

/-- Every odd exponent satisfying the two exact balances in the registered
R4.H1 branch exceeds 127, uniformly in both finite sets and the core. -/
private theorem registered_odd_gt_127 {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) : 127 < a := by
  by_contra! hi
  have cases := ResidualOddChains6070.registered_odd_cases_through_127 T S hq ha hi eligible admissible
  have three : 3 ∉ T := fun h => eligible.2.2.2.2 3 h
    (by simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1)
  have prime : ∀ p ∈ T, Nat.Prime p := fun p hp => (tp p hp).1
  have oddp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(tp p hp).1,(tp p hp).2.1⟩
  have budget := SevenBudget.dyadic_support_bound T q k j k₀ (hq.odd_of_ne_two q2) oddp outer
  rcases cases with ⟨rfl,rfl,_,rfl,rfl,_⟩ | ⟨rfl,rfl,_,rfl,rfl,_⟩ | ⟨rfl,rfl,_,rfl,rfl,_⟩
  · have b := SevenBudget.support_bound T k oddp (by simpa using outer)
    exact ResidualSevenRatio6070.eleven_core_impossible k T hk
      (fun p hp => ⟨(tp p hp).1,(tp p hp).2.1,fun e => three (e ▸ hp)⟩)
      b.1 b.2 (by simpa using outer)
  · exact ResidualThirteenRatio6070.core_683_impossible k T hk
      (ResidualOuterSupport6070.exceptional_683_support T three prime outer)
      (by omega) (fun h => by have z := budget.2 h; omega) (by simpa using outer)
  · exact ResidualNineteenOuter6070.core_43691_impossible T k hk prime three
      (by omega) (by simpa using outer)

end ResidualOddGap6070

namespace ResidualOddChains6070


private theorem index_169_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬169 ∣ a := by
  intro hd
  have component : 4929910764223610387 ∣ 2^169+1 := by decide
  obtain ⟨p, hp, hpD, hm⟩ := prime_two_mod_three (n := 4929910764223610387) (by decide)
  have mem := seed_mem S ha hd pr supply hp (hpD.trans component)
  exact support_residue S ha hq avoid pr bal mem hm


end ResidualOddChains6070

namespace ResidualOddChains6070





private theorem prime_56393 : Nat.Prime 56393 :=
  prime_of_lucas 56393 3 4 [(2, 3), (7, 1), (19, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private theorem prime_112787 : Nat.Prime 112787 :=
  prime_of_lucas 112787 2 5 [(2, 1), (56393, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_56393)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1087 : Nat.Prime 1087 :=
  prime_of_lucas 1087 3 3 [(2, 1), (3, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 181))
    (by decide +kernel) (by decide +kernel)

private theorem prime_358711 : Nat.Prime 358711 :=
  prime_of_lucas 358711 3 5 [(2, 1), (3, 1), (5, 1), (11, 1), (1087, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1087)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4304533 : Nat.Prime 4304533 :=
  prime_of_lucas 4304533 2 6 [(2, 2), (3, 1), (358711, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_358711)
    (by decide +kernel) (by decide +kernel)

private theorem prime_17218133 : Nat.Prime 17218133 :=
  prime_of_lucas 17218133 2 7 [(2, 2), (4304533, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_4304533)
    (by decide +kernel) (by decide +kernel)

private theorem prime_19419815666711 : Nat.Prime 19419815666711 :=
  prime_of_lucas 19419815666711 11 12 [(2, 1), (5, 1), (112787, 1), (17218133, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_112787
      · exact prime_17218133)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3091013220039056449 : Nat.Prime 3091013220039056449 :=
  prime_of_lucas 3091013220039056449 13 16 [(2, 6), (3, 1), (829, 1), (19419815666711, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 829)
      · exact prime_19419815666711)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1109 : Nat.Prime 1109 :=
  prime_of_lucas 1109 2 3 [(2, 2), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_53233 : Nat.Prime 53233 :=
  prime_of_lucas 53233 5 4 [(2, 4), (3, 1), (1109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1109)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5494301 : Nat.Prime 5494301 :=
  prime_of_lucas 5494301 2 6 [(2, 2), (5, 2), (7, 1), (47, 1), (167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 167))
    (by decide +kernel) (by decide +kernel)

private theorem prime_472509887 : Nat.Prime 472509887 :=
  prime_of_lucas 472509887 5 8 [(2, 1), (43, 1), (5494301, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 43)
      · exact prime_5494301)
    (by decide +kernel) (by decide +kernel)

private theorem prime_32039950417697 : Nat.Prime 32039950417697 :=
  prime_of_lucas 32039950417697 3 12 [(2, 5), (13, 1), (163, 1), (472509887, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 163)
      · exact prime_472509887)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3411165361170528803 : Nat.Prime 3411165361170528803 :=
  prime_of_lucas 3411165361170528803 2 16 [(2, 1), (53233, 1), (32039950417697, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_53233
      · exact prime_32039950417697)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6874301617534827509350575768454356245025403 : Nat.Prime 6874301617534827509350575768454356245025403 :=
  prime_of_lucas 6874301617534827509350575768454356245025403 3 36 [(2, 1), (3, 1), (7, 1), (19, 2), (43, 1), (3091013220039056449, 1), (3411165361170528803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 43)
      · exact prime_3091013220039056449
      · exact prime_3411165361170528803)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1051 : Nat.Prime 1051 :=
  prime_of_lucas 1051 7 3 [(2, 1), (3, 1), (5, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12613 : Nat.Prime 12613 :=
  prime_of_lucas 12613 2 4 [(2, 2), (3, 1), (1051, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1051)
    (by decide +kernel) (by decide +kernel)

private theorem prime_126131 : Nat.Prime 126131 :=
  prime_of_lucas 126131 2 5 [(2, 1), (5, 1), (12613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_12613)
    (by decide +kernel) (by decide +kernel)

private theorem index_361_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬361 ∣ a := by
  intro hd
  have first := index_19_forces S ha hq avoid pr supply bal ((by decide : 19 ∣ 361).trans hd)
  have mem : 6874301617534827509350575768454356245025403 ∈ S :=
    seed_mem S ha hd pr supply prime_6874301617534827509350575768454356245025403 (by
      refine ⟨683281797465278217782340563418563429423831645388289925725097884851, ?_⟩
      calc
        (2:ℕ)^361+1 = 2^180*2^181+1 := by rw [← pow_add]
        _ = _ := by decide)
  have next := successor_forces S ha hq avoid pr bal mem prime_126131
    (by decide) (by decide) (by decide)
  omega


end ResidualOddChains6070

namespace ResidualOddChains6070

/-- An arithmetical extraction requiring no structural assumptions on the integer. -/
private theorem large_prime_of_small_divisors {a : ℕ} (large : 127 < a)
    (small : ∀ d : ℕ, d ∣ a → d ≤ 127 → d=1 ∨ d=7 ∨ d=13 ∨ d=19)
    (mix₁ : ¬(7 ∣ a ∧ 13 ∣ a)) (mix₂ : ¬(7 ∣ a ∧ 19 ∣ a))
    (mix₃ : ¬(13 ∣ a ∧ 19 ∣ a))
    (s₇ : ¬49 ∣ a) (s₁₃ : ¬169 ∣ a) (s₁₉ : ¬361 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a := by
  by_contra no
  have bounded {p : ℕ} (hp : p.Prime) (dp : p ∣ a) : p ≤ 127 := by
    by_contra h
    exact no ⟨p,hp,by omega,dp⟩
  have choice {p : ℕ} (hp : p.Prime) (dp : p ∣ a) : p=7 ∨ p=13 ∨ p=19 :=
    (small p dp (bounded hp dp)).resolve_left hp.ne_one
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  obtain ⟨m,hm⟩ := (show ∃ m : ℕ, a=p*m from dp)
  have mn : m ≠ 1 := by
    intro e
    have eq := hm.trans (show p*m=p by rw [e,mul_one])
    have ub := bounded hp dp
    omega
  obtain ⟨r,hr,rm⟩ := Nat.exists_prime_and_dvd mn
  have dr : r ∣ a := hm ▸ rm.trans (dvd_mul_left m p)
  have pair : p*r ∣ a := hm ▸ Nat.mul_dvd_mul_left p rm
  rcases choice hp dp with rfl | rfl | rfl <;>
    rcases choice hr dr with rfl | rfl | rfl
  all_goals first | exact s₇ pair | exact s₁₃ pair | exact s₁₉ pair |
    exact mix₁ ⟨dp,dr⟩ | exact mix₁ ⟨dr,dp⟩ | exact mix₂ ⟨dp,dr⟩ |
    exact mix₂ ⟨dr,dp⟩ | exact mix₃ ⟨dp,dr⟩ | exact mix₃ ⟨dr,dp⟩

/-- Only 169 and 361 remain as extra assumptions in the residual specialization. -/
private theorem residual_large_prime {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (large : 127 < a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (s₁₃ : ¬169 ∣ a) (s₁₉ : ¬361 ∣ a) : ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a := by
  have at7 := seven_forces_eleven S ha hq avoid pr supply bal
  have at13 := thirteen_forces_683 S ha hq avoid pr supply bal
  have at19 := index_19_forces S ha hq avoid pr supply bal
  refine large_prime_of_small_divisors large (fun d hd ub => sharp_divisors_through_127 S ha hq avoid pr supply bal hd ub)
    ?_ ?_ ?_ (forty_nine_excluded S ha hq avoid pr supply bal) s₁₃ s₁₉
  · rintro ⟨v,w⟩
    have := at7 v
    have := at13 w
    omega
  · rintro ⟨v,w⟩
    have := at7 v
    have := at19 w
    omega
  · rintro ⟨v,w⟩
    have := at13 v
    have := at19 w
    omega

end ResidualOddChains6070

namespace ResidualOddGap6070

/-- A large prime factor is necessary, with no bound on the exponent or the support. -/
private theorem registered_odd_has_large_prime {a q k k₀ j : ℕ} (T S : Finset ℕ)
    (hq : q.Prime) (q2 : q ≠ 2) (hk : 2 ≤ k) (ha : Odd a)
    (tp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (outer : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^k₀*q^k*∏ p ∈ T,p)
    (eligible : 5 ≤ a ∧ k₀ ≤ a ∧ ¬q ∣ 2^a+1 ∧ Squarefree (2^a+1) ∧
      ∀ r ∈ T, ¬r ∣ 2^a+1)
    (admissible : 1 ≤ S.card ∧ S.card ≤ a+1-k₀ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
      (2^a+1 ∣ ∏ p ∈ S,p) ∧ (q^j ∣ ∏ p ∈ S,(1+p)) ∧
      (2^a+1)*(∏ p ∈ S,(1+p)) = 2^(a+1-k₀)*q^j*(∏ p ∈ S,p)) : ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a := by
  have large := registered_odd_gt_127 T S hq q2 hk ha tp outer eligible admissible
  have avoid := eligible.2.2.1
  obtain ⟨_,_,points,supply,_,balance⟩ := admissible
  have pr : ∀ p ∈ S, p.Prime := fun p hp => (points p hp).1
  have e13 := ResidualOddChains6070.index_169_excluded S ha hq avoid pr supply balance
  have e19 := ResidualOddChains6070.index_361_excluded S ha hq avoid pr supply balance
  exact ResidualOddChains6070.residual_large_prime S ha large hq avoid pr supply balance e13 e19

end ResidualOddGap6070

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1_H2_R1.H1 :=
  ResidualOddGap6070.registered_odd_has_large_prime
