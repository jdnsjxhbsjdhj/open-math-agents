import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H1_R1
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-! Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H1 (squarefree `m`, `gcd(m, F) > 1` with `F = ∏(2r+1)`).
With `n = m p q` squarefree, the parent equation says `a(n) = n` with `ω(n) = ω(m) + 2` (`squarefree_lift`).
The even-count lemma of reduction `R2` and the merged proof of `OeisA245211.conjecture.R2.H1` (odd prime-power
counts), copied here since they cannot be imported, leave only odd `ω(m)` with `ω(m) + 2` not a prime power.
For `ω(m) ≥ 63`, `family3` also removes every `m` with all primes above `4K`, `4(K+2)F + m ≤ (K²+K)m` and
`m > 2K(K+1) gcd(m, F)` (`K = 4·2^ω + 1`): then `m / gcd(m, F)` divides the larger of `2p+1`, `2q+1`, which is
too big for `XY = 4KmF`. Open: `H1` (`ω(m) ≤ 61`, closed by the merged proof of `R2.H2`) and `H2`. -/

namespace A245211Base

open Finset

theorem divisorSum_fixed_point {n : ℕ} (hn : n ≠ 0)
    (ha : OeisA245211.a n = n) :
    (∑ d ∈ n.divisors, d * d.divisors.card) = (n.divisors.card + 1) * n := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hn, sum_insert Nat.self_notMem_properDivisors]
  change n * n.divisors.card + OeisA245211.a n = _
  rw [ha]
  ring

theorem divisorSum_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * d.divisors.card) =
      (∑ d ∈ m.divisors, d * d.divisors.card) * (∑ d ∈ n.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    x.val.1 * x.val.2 * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (f := fun x : ℕ × ℕ => x.1 * x.2 * (x.1 * x.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

theorem squarefree_product_data (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, d * d.divisors.card) = ∏ p ∈ P, (2 * p + 1) ∧
      (∏ p ∈ P, p).divisors.card = 2 ^ P.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp' := hp p (mem_insert_self p P)
    have hP q (hq : q ∈ P) := hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ P, q) := by
      apply hp'.coprime_iff_not_dvd.mpr
      intro h
      obtain ⟨q, hq, hd⟩ := (hp'.prime.dvd_finsetProd_iff id).mp h
      exact hpP ((Nat.prime_dvd_prime_iff_eq hp' (hP q hq)).mp hd ▸ hq)
    have hdiv : p.divisors.card = 2 := by simp [hp'.divisors, Ne.symm hp'.ne_one]
    have hsum : (∑ d ∈ p.divisors, d * d.divisors.card) = 2 * p + 1 := by
      simp [hp'.divisors, Ne.symm hp'.ne_one, mul_comm, add_comm]
    obtain ⟨hs, hd⟩ := ih hP
    rw [prod_insert hpP, prod_insert hpP, card_insert_of_notMem hpP, divisorSum_mul hc,
      hc.card_divisors_mul, hdiv, hsum, hs, hd, pow_succ']
    exact ⟨rfl, rfl⟩

/-- Product equation for the distinct primes of a squarefree fixed point. -/
theorem squarefree_fixed_point_product {n : ℕ} (hs : Squarefree n) (ha : OeisA245211.a n = n) :
    (∏ p ∈ n.primeFactors, (2 * p + 1)) =
      (2 ^ n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, p := by
  have hn := Nat.prod_primeFactors_of_squarefree hs
  obtain ⟨hsum, hcard⟩ := squarefree_product_data n.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rw [hn] at hsum hcard
  rw [← hsum, hn, divisorSum_fixed_point hs.ne_zero ha, hcard]

theorem baseProduct_lt {ι : Type*} (p : ι → ℕ) (s : Finset ι)
    (hs : s.Nonempty) (hp : ∀ i, (p i).Prime) :
    2 ^ s.card * (∏ i ∈ s, p i) < ∏ i ∈ s, (2 * p i + 1) := by
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_lt_prod_of_nonempty (fun i _ => by have := (hp i).pos; positivity)
    (fun _ _ => Nat.lt_succ_self _) hs

theorem large_prime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hr : 2 ≤ Fintype.card ι)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (i : ι) : 2 ^ (Fintype.card ι - 1) < p i := by
  let s : Finset ι := univ.erase i
  have hcard : s.card = Fintype.card ι - 1 := by simp [s]
  have hc : s.card + 1 = Fintype.card ι := by omega
  have hs : s.Nonempty := card_pos.mp (by omega)
  have hpos : 0 < ∏ j ∈ s, p j := prod_pos fun j _ => (hp j).pos
  have hp1 : (2 * p i + 1) * (∏ j ∈ s, (2 * p j + 1)) =
      (2 ^ Fintype.card ι + 1) * (p i * ∏ j ∈ s, p j) := by
    dsimp [s]
    rw [mul_prod_erase _ (fun j => 2 * p j + 1) (mem_univ i),
      mul_prod_erase _ p (mem_univ i)]
    exact hprod
  have hlt := Nat.mul_lt_mul_of_pos_left (baseProduct_lt p s hs hp) (by positivity : 0 < 2 * p i + 1)
  rw [hp1, ← hc, pow_succ] at hlt
  simp only [← mul_assoc] at hlt
  have := (Nat.mul_lt_mul_right hpos).mp hlt
  have hgoal : 2 ^ s.card < p i := by nlinarith only [this]
  simpa [hcard] using hgoal

theorem even_prime_product_impossible (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hlarge : 3 ≤ P.card) (heven : Even P.card)
    (he : (∏ p ∈ P, (2 * p + 1)) = (2 ^ P.card + 1) * ∏ p ∈ P, p) : False := by
  have hc : Fintype.card P = P.card := by simp
  have htype : (∏ i : P, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card P + 1) * ∏ i : P, (i : ℕ) := by
    rw [hc]
    calc
      (∏ i : P, (2 * (i : ℕ) + 1)) = ∏ p ∈ P, (2 * p + 1) :=
        prod_coe_sort P (fun p => 2 * p + 1)
      _ = (2 ^ P.card + 1) * ∏ p ∈ P, p := he
      _ = (2 ^ P.card + 1) * ∏ i : P, (i : ℕ) :=
        congrArg (fun x : ℕ => (2 ^ P.card + 1) * x) (prod_coe_sort P (fun p => p)).symm
  have hpLarge (p : ℕ) (hm : p ∈ P) : 3 < p := by
    have hb := large_prime (fun i : P => (i : ℕ)) (fun i => hp i i.property)
      (by rw [hc]; omega) htype ⟨p, hm⟩
    change 2 ^ (Fintype.card P - 1) < p at hb
    rw [hc] at hb
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ P.card - 1 by omega)
    omega
  have hcast : (∏ p ∈ P, (2 * (p : ZMod 3) + 1)) =
        ((2 : ZMod 3) ^ P.card + 1) * ∏ p ∈ P, (p : ZMod 3) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod, Nat.cast_one, Nat.cast_ofNat]
      using congrArg (fun x : ℕ => (x : ZMod 3)) he
  have hpow : (2 : ZMod 3) ^ P.card = 1 := by
    rw [show (2 : ZMod 3) = -1 by decide, heven.neg_one_pow]
  have hnz (p : ℕ) (hm : p ∈ P) : (p : ZMod 3) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff p 3).mp hz
    have hp3 := (Nat.prime_dvd_prime_iff_eq (by decide) (hp p hm)).mp hd
    exact (hpLarge p hm).ne hp3
  have hright : ((2 : ZMod 3) ^ P.card + 1) * ∏ p ∈ P, (p : ZMod 3) ≠ 0 :=
    mul_ne_zero (by rw [hpow]; decide) (prod_ne_zero_iff.mpr hnz)
  have test : ∀ z : ZMod 3, z ≠ 0 → 2 * z + 1 ≠ 0 → z = 2 := by decide
  have ht (p : ℕ) (hm : p ∈ P) : (p : ZMod 3) = 2 := by
    apply test _ (hnz p hm)
    intro hz
    exact hright (hcast.symm.trans (prod_eq_zero hm hz))
  have hleft : (∏ p ∈ P, (2 * (p : ZMod 3) + 1)) = 1 := by
    calc
      (∏ p ∈ P, (2 * (p : ZMod 3) + 1)) = ∏ _p ∈ P, (2 : ZMod 3) :=
        prod_congr rfl fun p hm => by rw [ht p hm]; decide
      _ = 1 := by rw [prod_const, hpow]
  have hprod : (∏ p ∈ P, (p : ZMod 3)) = 1 := by
    rw [prod_congr rfl ht, prod_const, hpow]
  rw [hleft, hpow, hprod] at hcast
  exact (by decide : (1 : ZMod 3) ≠ (1 + 1) * 1) hcast

end A245211Base

namespace A245211

open Finset Function
open A245211Base (baseProduct_lt large_prime squarefree_fixed_point_product)

section PrimeProducts

variable {ι : Type*}
variable (p : ι → ℕ)

private theorem baseProduct (s : Finset ι) :
    2 ^ s.card * (∏ i ∈ s, p i) ≤ ∏ i ∈ s, (2 * p i + 1) := by
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_le_prod' fun _ _ => Nat.le_succ _

variable [Fintype ι] [DecidableEq ι]

private theorem closed_eq_univ (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (hf : ι → ι) (hdvd : ∀ i, p i ∣ 2 * p (hf i) + 1)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (s : Finset ι) (hs : s.Nonempty) (hclosed : ∀ i ∈ s, hf i ∈ s) : s = univ := by
  have hd : (∏ i ∈ s, p i) ∣ ∏ i ∈ s, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hne (hinj h)))
    · intro i hi
      exact (hdvd i).trans (dvd_prod_of_mem _ (hclosed i hi))
  obtain ⟨d, hd⟩ := hd
  have hpos : 0 < ∏ i ∈ s, p i := prod_pos fun i _ => (hp i).pos
  have hds : 2 ^ s.card + 1 ≤ d := by
    have hh := baseProduct_lt p s hs hp
    rw [hd, mul_comm (∏ i ∈ s, p i)] at hh
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hpos).mp hh)
  let t := univ \ s
  have hdis : Disjoint t s := disjoint_sdiff_self_left
  have hunion : t ∪ s = univ := sdiff_union_of_subset (subset_univ s)
  have hcard : Fintype.card ι = t.card + s.card := by
    rw [← card_union_of_disjoint hdis, hunion, card_univ]
  have hbalance : d * (∏ i ∈ t, (2 * p i + 1)) =
      (2 ^ (t.card + s.card) + 1) * ∏ i ∈ t, p i := by
    rw [← hunion, prod_union hdis, prod_union hdis, hd, hcard] at hprod
    apply Nat.eq_of_mul_eq_mul_right hpos
    linarith only [hprod]
  by_contra hne
  have ht : t.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    apply hne
    simpa [he] using hunion
  have ht2 : 2 ≤ 2 ^ t.card := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (card_pos.mpr ht))
  have htp : 0 < ∏ i ∈ t, p i := prod_pos fun i _ => (hp i).pos
  have hle := Nat.mul_le_mul hds (baseProduct p t)
  rw [hbalance, pow_add, ← mul_assoc] at hle
  have : (2 ^ s.card + 1) * 2 ^ t.card ≤ 2 ^ t.card * 2 ^ s.card + 1 :=
    le_of_mul_le_mul_right hle htp
  rw [add_mul, one_mul, mul_comm (2 ^ s.card)] at this
  omega

private theorem orbit_length (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (f : ι → ι) (hdvd : ∀ i, p i ∣ 2 * p (f i) + 1)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    [Nonempty ι] : Bijective f ∧ ∀ x, minimalPeriod f x = Fintype.card ι := by
  have hsurj : Surjective f := by
    intro x
    have hi : univ.image f = univ := closed_eq_univ p hp hinj f hdvd hprod _
      (univ_nonempty.image f) (fun i _ => mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    obtain ⟨y, _, hy⟩ := mem_image.mp (hi ▸ mem_univ x)
    exact ⟨y, hy⟩
  have hfinj : Injective f := Finite.injective_iff_surjective.mpr hsurj
  refine ⟨⟨hfinj, hsurj⟩, fun x => ?_⟩
  let r := minimalPeriod f x
  have hr : 0 < r := minimalPeriod_pos_of_mem_periodicPts (hfinj.mem_periodicPts x)
  let s := (range r).image fun i => f^[i] x
  have hs : s.Nonempty := ⟨x, mem_image.mpr ⟨0, mem_range.mpr hr, rfl⟩⟩
  have hclosed (i : ι) (hi : i ∈ s) : f i ∈ s := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    apply mem_image.mpr
    refine ⟨(j + 1) % r, mem_range.mpr (Nat.mod_lt _ hr), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have hu := closed_eq_univ p hp hinj f hdvd hprod s hs hclosed
  have hcard : s.card = r := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi)
      (mem_range.mp hj)).mp hij
  rw [hu, card_univ] at hcard
  exact hcard.symm

end PrimeProducts

private theorem factor_residue_of_prime_power_count {q k ℓ : ℕ} (hq : q.Prime)
    (hl : ℓ.Prime) (hl3 : ℓ ≠ 3) (hdvd : ℓ ∣ 2 ^ (q ^ k) + 1) : (ℓ : ZMod q) = 1 := by
  let : Fact ℓ.Prime := ⟨hl⟩
  have hsum : (2 : ZMod ℓ) ^ (q ^ k) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ (q ^ k) + 1) ℓ).mpr hdvd
  have hneg : (2 : ZMod ℓ) ^ (q ^ k) = -1 := by linear_combination hsum
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    intro hz
    simp [hz, zero_pow (pow_ne_zero _ hq.ne_zero)] at hsum
  have hoDvd : orderOf (2 : ZMod ℓ) ∣ 2 * q ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hneg]
    ring
  have hqDvd : q ∣ orderOf (2 : ZMod ℓ) := by
    by_contra hn
    have hcop := (hq.coprime_iff_not_dvd.mpr hn).symm.pow_right k
    have hdiv := hcop.dvd_of_dvd_mul_right hoDvd
    have hsq := orderOf_dvd_iff_pow_eq_one.mp hdiv
    have h3 : (3 : ZMod ℓ) = 0 := by linear_combination hsq
    have hp3 : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h3
    exact hl3 ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp hp3)
  obtain ⟨a, ha⟩ := hqDvd.trans (ZMod.orderOf_dvd_card_sub_one htwo)
  have he : ℓ = q * a + 1 := by have := hl.pos; omega
  simp [he]

private theorem factor_without_three {q k d : ℕ} (hq : q.Prime)
    (hdvd : d ∣ 2 ^ (q ^ k) + 1) (h3 : ¬ 3 ∣ d) : (d : ZMod q) = 1 := by
  revert hdvd h3
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul ℓ d hl ih =>
    intro hdvd h3
    have hne : ℓ ≠ 3 := by rintro rfl; exact h3 (dvd_mul_right ..)
    have hℓ := factor_residue_of_prime_power_count hq hl hne ((dvd_mul_right ℓ d).trans hdvd)
    have hd := ih ((dvd_mul_left d ℓ).trans hdvd) (fun h => h3 (h.trans (dvd_mul_left d ℓ)))
    simp [Nat.cast_mul, hℓ, hd]

private theorem three_divides_pow_add_one {r : ℕ} (ho : Odd r) : 3 ∣ 2 ^ r + 1 := by
  have h : (2 : ZMod 3) = -1 := by decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h, ho.neg_one_pow, neg_add_cancel]

private theorem nine_not_dvd_pow_add_one {r : ℕ} (ho : Odd r) (hr : ¬ 3 ∣ r) :
    ¬ 9 ∣ 2 ^ r + 1 := by
  have hr6 : r % 6 = 1 ∨ r % 6 = 5 := by
    rw [Nat.odd_iff] at ho
    rw [Nat.dvd_iff_mod_eq_zero] at hr
    omega
  have hsmall : (2 : ZMod 9) ^ r = (2 : ZMod 9) ^ (r % 6) := by
    nth_rw 1 [← Nat.mod_add_div r 6]
    rw [pow_add, pow_mul, show (2 : ZMod 9) ^ 6 = 1 by decide, one_pow, mul_one]
  intro h
  have hzero := (ZMod.natCast_eq_zero_iff (2 ^ r + 1) 9).mpr h
  push_cast at hzero
  rw [hsmall] at hzero
  rcases hr6 with h | h
  · rw [h] at hzero
    exact (by decide : (2 : ZMod 9) ^ 1 + 1 ≠ 0) hzero
  · rw [h] at hzero
    exact (by decide : (2 : ZMod 9) ^ 5 + 1 ≠ 0) hzero

private theorem pow_two_add_one_lt_pow_three {r : ℕ} (hr : 2 ≤ r) :
    2 ^ r + 1 < 3 ^ r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hle : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
  have hpos : 0 < (2 : ℕ) ^ t := by positivity
  norm_num [pow_add]
  omega

private theorem three_divides_coordinate {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (h : 3 ∣ ∏ i, d i) : ∃ i, 3 ∣ d i := by
  obtain ⟨i, _, hi⟩ := ((show Nat.Prime 3 by decide).prime.dvd_finsetProd_iff d).mp h
  exact ⟨i, hi⟩

private theorem other_coordinates_not_dvd_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {i j : ι} (hi : 3 ∣ d i) (hij : j ≠ i) (hprod : ¬ 9 ∣ ∏ k, d k) :
    ¬ 3 ∣ d j := by
  intro hj
  have hm : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hij, mem_univ _⟩
  have hrest := hj.trans (dvd_prod_of_mem d hm)
  apply hprod
  rw [← mul_prod_erase univ d (mem_univ i)]
  exact mul_dvd_mul hi hrest

private theorem prime_power_cycle_impossible {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ι → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (hprod : (∏ i, (2 * p i + 1)) = (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    {q k : ℕ} (hq : q.Prime) (ho : Odd q) (hk : 0 < k)
    (hr : Fintype.card ι = q ^ k) : False := by
  let r := Fintype.card ι
  have hrq : q ≤ r := by simpa only [r, hr] using Nat.le_self_pow hk.ne' q
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    rw [Nat.odd_iff] at ho
    omega
  have hr3 : 3 ≤ r := hq3.trans hrq
  have hlarge (i : ι) : r < p i := by
    have hb := large_prime p hp (by omega : 2 ≤ r) hprod i
    change 2 ^ (r - 1) < p i at hb
    have hl : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
    omega
  have hord : Odd r := by simpa only [r, hr] using (show Odd (q ^ k) from ho.pow)
  have hdiv (i : ι) : ∃ j : ι, p i ∣ 2 * p j + 1 := by
    have hd : p i ∣ ∏ j, p j := dvd_prod_of_mem p (mem_univ i)
    have hL : p i ∣ ∏ j, (2 * p j + 1) := by
      rw [hprod]
      exact dvd_mul_of_dvd_right hd _
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff (fun j => 2 * p j + 1)).mp hL
    exact ⟨j, hj⟩
  choose f hf using hdiv
  obtain ⟨hbij, hperiod⟩ := orbit_length p hp hinj f hf hprod
  choose d he using hf
  have hprod_d : (∏ i, d i) = 2 ^ r + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, d i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (he i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ r + 1) := hprod.trans (mul_comm _ _)
  have hd (i : ι) : d i ∣ 2 ^ (q ^ k) + 1 := by
    rw [← hr, ← hprod_d]
    exact dvd_prod_of_mem d (mem_univ i)
  let z (i : ι) : ZMod q := p i
  have hnz (i : ι) : z i ≠ 0 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (p i) q).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hz
    exact (hrq.trans_lt (hlarge i)).ne heq
  have hE (i : ι) : 2 * z (f i) + 1 = (d i : ZMod q) * z i := by
    have hc := congrArg (fun a : ℕ => (a : ZMod q)) (he i)
    change ((2 * p (f i) + 1 : ℕ) : ZMod q) = ((p i * d i : ℕ) : ZMod q) at hc
    push_cast at hc
    simpa [z, mul_comm] using hc
  obtain ⟨x, hx⟩ := three_divides_coordinate d (by rw [hprod_d]; exact three_divides_pow_add_one hord)
  by_cases hq_eq : q = 3
  · subst q
    have zero_step : ∀ b : ZMod 3, 2 * b + 1 = 0 → b = 1 := by decide
    have unit_step : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → 2 * b + 1 = a → a = 2 := by decide
    have d_zero_of_val_one (i : ι) (hi : z i = 1) : 3 ∣ d i := by
      by_contra nh
      have hh := hE i
      rw [factor_without_three hq (hd i) nh, one_mul] at hh
      have heq := unit_step (z i) (z (f i)) (hnz i) (hnz (f i)) hh
      exact (by decide : (1 : ZMod 3) ≠ 2) (hi.symm.trans heq)
    have val_one_of_d_zero (i : ι) (hi : 3 ∣ d i) : z (f i) = 1 := by
      have hh := hE i
      rw [(ZMod.natCast_eq_zero_iff (d i) 3).mpr hi, zero_mul] at hh
      exact zero_step _ hh
    let s := univ.filter fun i => z i = 1
    have hs : s.Nonempty := ⟨f x, mem_filter.mpr ⟨mem_univ _, val_one_of_d_zero x hx⟩⟩
    have hclosed (i : ι) (hi : i ∈ s) : f i ∈ s :=
      mem_filter.mpr ⟨mem_univ _, val_one_of_d_zero i (d_zero_of_val_one i (mem_filter.mp hi).2)⟩
    have hsu := closed_eq_univ p hp hinj f (fun i => ⟨d i, he i⟩) hprod s hs hclosed
    have hthree : 3 ^ r ∣ 2 ^ r + 1 := by
      change 3 ^ Fintype.card ι ∣ 2 ^ r + 1
      rw [← hprod_d, ← card_univ (α := ι), ← prod_const]
      apply prod_dvd_prod_of_dvd
      intro i _
      have hi : i ∈ s := by rw [hsu]; exact mem_univ i
      change i ∈ univ.filter (fun j => z j = 1) at hi
      exact d_zero_of_val_one i (mem_filter.mp hi).2
    exact (not_le_of_gt (pow_two_add_one_lt_pow_three (by omega)))
      (Nat.le_of_dvd (by positivity) hthree)
  · let : Fact q.Prime := ⟨hq⟩
    have hthree : Nat.Prime 3 := by decide
    have h3q : ¬ 3 ∣ q := fun h => hq_eq ((Nat.prime_dvd_prime_iff_eq hthree hq).mp h).symm
    have h3r : ¬ 3 ∣ r := by
      intro h
      change 3 ∣ Fintype.card ι at h
      rw [hr] at h
      exact h3q (hthree.dvd_of_dvd_pow h)
    have h9 : ¬ 9 ∣ ∏ i, d i := by rw [hprod_d]; exact nine_not_dvd_pow_add_one hord h3r
    have hothers (i : ι) (hi : i ≠ x) : (d i : ZMod q) = 1 :=
      factor_without_three hq (hd i) (other_coordinates_not_dvd_three hx hi h9)
    have hfirst : (d x : ZMod q) = 3 := by
      obtain ⟨u, hu⟩ := hx
      have hud : u ∣ d x := hu ▸ dvd_mul_left u 3
      have hu3 : ¬ 3 ∣ u := by
        intro h
        apply h9
        apply dvd_trans _ (dvd_prod_of_mem d (mem_univ x))
        rw [hu]
        exact mul_dvd_mul dvd_rfl h
      rw [hu, Nat.cast_mul, factor_without_three hq (hud.trans (hd x)) hu3, mul_one]
      norm_num
    have htwo : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff 2 q).mp hz
      have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
      omega
    have hDiv : q - 1 ∣ r - 1 := by
      simpa only [r, hr] using Nat.sub_one_dvd_pow_sub_one q k
    have hpow : (2 : ZMod q) ^ (r - 1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((ZMod.orderOf_dvd_card_sub_one htwo).trans hDiv)
    let y (i : ℕ) := z (f^[i] x) + 1
    have hyr : y r = y 0 := by
      have hloop : f^[r] x = x := by
        change f^[Fintype.card ι] x = x
        rw [← hperiod x, iterate_minimalPeriod]
      simp [y, hloop]
    have hstep (i : ℕ) (hi : 0 < i) (hir : i < r) : 2 * y (i + 1) = y i := by
      have hne : f^[i] x ≠ x := by
        intro heq
        have hl : i < minimalPeriod f x := (hperiod x).symm ▸ hir
        have h0 : 0 < minimalPeriod f x := by rw [hperiod]; omega
        have := (iterate_eq_iterate_iff_of_lt_minimalPeriod hl h0).mp heq
        omega
      have hh := hE (f^[i] x)
      rw [hothers _ hne, one_mul] at hh
      change 2 * (z (f^[i + 1] x) + 1) = z (f^[i] x) + 1
      rw [iterate_succ_apply']
      linear_combination hh
    have chain (j : ℕ) (hj : j < r) : (2 : ZMod q) ^ j * y r = y (r - j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_assoc, ih (by omega), show r - j = r - (j + 1) + 1 by omega]
        exact hstep _ (by omega) (by omega)
    have hy1 : y 1 = y 0 := by
      have hh := chain (r - 1) (by omega)
      rw [hpow, one_mul, show r - (r - 1) = 1 by omega, hyr] at hh
      exact hh.symm
    have hz1 : z (f x) = z x := by
      dsimp [y] at hy1
      exact add_right_cancel hy1
    have hzx : z x = 1 := by
      have hh := hE x
      rw [hfirst, hz1] at hh
      linear_combination -hh
    have hy2 := chain (r - 2) (by omega)
    rw [show r - (r - 2) = 2 by omega, hyr] at hy2
    have hy0 : y 0 = 2 := by norm_num [y, hzx]
    rw [hy0, ← pow_succ, show r - 2 + 1 = r - 1 by omega, hpow] at hy2
    dsimp [y] at hy2
    exact hnz _ (by linear_combination -hy2)

/-- No squarefree fixed point has an odd prime-power number of prime factors. -/
theorem no_squarefree_fixed_point_odd_prime_power_count {n q k : ℕ}
    (hs : Squarefree n) (hq : q.Prime) (ho : Odd q) (hk : 0 < k)
    (hr : n.primeFactors.card = q ^ k) : OeisA245211.a n ≠ n := by
  classical
  intro ha
  let P := n.primeFactors
  have hp (p : ℕ) (hm : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors hm
  have he : (∏ p ∈ P, (2 * p + 1)) = (2 ^ P.card + 1) * ∏ p ∈ P, p :=
    squarefree_fixed_point_product hs ha
  have hPos : 0 < P.card := hr ▸ pow_pos hq.pos _
  let : Nonempty P := (card_pos.mp hPos).to_subtype
  refine prime_power_cycle_impossible
    (p := fun i : P => (i : ℕ)) (fun i => hp i i.property) Subtype.val_injective ?_ hq ho hk ?_
  · have hc : Fintype.card P = P.card := by simp
    rw [hc]
    calc
      (∏ i : P, (2 * (i : ℕ) + 1)) = ∏ p ∈ P, (2 * p + 1) :=
        Finset.prod_coe_sort P (fun p => 2 * p + 1)
      _ = (2 ^ P.card + 1) * ∏ p ∈ P, p := he
      _ = (2 ^ P.card + 1) * ∏ i : P, (i : ℕ) :=
        congrArg (fun x : ℕ => (2 ^ P.card + 1) * x)
          (Finset.prod_coe_sort P (fun p => p)).symm
  · simpa using hr

end A245211


namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1

open Finset

/-- One half of the integer core: the smaller cofactor is `X`; `m = g m₁` with `m₁ ∣ Q`. -/
lemma core4_half (m m1 g F K D P Q : ℤ) (hK5 : 5 ≤ K) (hm : 0 < m) (hmg : m = g * m1) (hg : 1 ≤ g)
    (hm2 : 2 * K * (K + 1) * g < m) (hD2 : m ≤ 2 * D) (hF4 : 4 * F ≤ K * m) (hX : m ≤ D * P - K * m)
    (hXY : D * P - K * m ≤ D * Q - K * m) (hprod : (D * P - K * m) * (D * Q - K * m) = K * m * (4 * F))
    (hsP : P ≤ 4 * K → m1 ≤ Q) : False := by
  have hDpos : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hKm : 0 < K * m := mul_pos hK0 hm
  have hm1 : 0 < m1 := by
    rcases lt_or_ge 0 m1 with h | h
    · exact h
    · exfalso
      have : g * m1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      linarith
  have hXpos : 0 < D * P - K * m := by linarith
  have hup : K * m * (4 * F) ≤ (K * m) * (K * m) := mul_le_mul_of_nonneg_left hF4 hKm.le
  have hXK : D * P - K * m ≤ K * m := by
    by_contra hc; push_neg at hc
    have h1 : (D * P - K * m) * (D * P - K * m) ≤ (D * P - K * m) * (D * Q - K * m) :=
      mul_le_mul_of_nonneg_left hXY hXpos.le
    have h2 := mul_self_lt_mul_self hKm.le hc
    linarith
  have hP : P ≤ 4 * K := by
    have h1 : D * P ≤ 2 * (K * m) := by linarith
    have hPpos : 0 < P := by
      by_contra hc; push_neg at hc
      have : D * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hDpos.le hc
      linarith
    have h2 : m * P ≤ 2 * D * P := mul_le_mul_of_nonneg_right hD2 hPpos.le
    have h3 : m * P ≤ m * (4 * K) := by
      have e : m * (4 * K) = 4 * (K * m) := by ring
      linarith
    exact le_of_mul_le_mul_left h3 hm
  have hmQ := hsP hP
  have hKg : K * g ≤ D := by
    have h1 : K * g ≤ K * (K + 1) * g := by
      have e : K * (K + 1) * g = (K * g) * (K + 1) := by ring
      rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ K + 1 by linarith)
        (show (0 : ℤ) ≤ K * g by nlinarith)
      linarith
    have h2 : 2 * K * (K + 1) * g = 2 * (K * (K + 1) * g) := by ring
    linarith
  have hY : m1 * (D - K * g) ≤ D * Q - K * m := by
    have := mul_le_mul_of_nonneg_left hmQ hDpos.le
    have e : m1 * (D - K * g) = D * m1 - K * m := by rw [hmg]; ring
    linarith
  have hlow : m * (m1 * (D - K * g)) ≤ (D * P - K * m) * (D * Q - K * m) :=
    mul_le_mul hX hY (mul_nonneg hm1.le (by linarith)) hXpos.le
  have hfin : (m * m1) * (D - K * g) ≤ (m * m1) * (K * K * g) := by
    have e1 : m * (m1 * (D - K * g)) = (m * m1) * (D - K * g) := by ring
    have e2 : (K * m) * (K * m) = (m * m1) * (K * K * g) := by rw [hmg]; ring
    linarith
  have h5 := le_of_mul_le_mul_left hfin (mul_pos hm hm1)
  have h6 : 2 * D ≤ 2 * K * (K + 1) * g := by nlinarith
  linarith

/-- Integer core of the third family. -/
lemma core4 (m m1 g F K t D P Q : ℤ) (ht : 1 ≤ t) (hK : K = 4 * t + 1) (hm : 0 < m) (hmg : m = g * m1)
    (hg : 1 ≤ g) (hFc : 4 * (K + 2) * F + m ≤ (K * K + K) * m) (hm2 : 2 * K * (K + 1) * g < m)
    (hD : D = K * m - 4 * F) (heq : 4 * F * P * Q = K * m * (P - 1) * (Q - 1)) (hP : K + 2 ≤ P)
    (hQ : K + 2 ≤ Q) (hsP : P ≤ 4 * K → m1 ≤ Q) (hsQ : Q ≤ 4 * K → m1 ≤ P) : False := by
  have hK5 : 5 ≤ K := by linarith
  have hDm : (K + 1) * m ≤ (K + 2) * D := by
    have e : (K + 2) * D - (K + 1) * m = (K * K + K) * m - (4 * (K + 2) * F + m) := by rw [hD]; ring
    linarith
  have hD2 : m ≤ 2 * D := by
    have h1 : (K + 2) * m ≤ (K + 2) * (2 * D) := by
      have : (K + 2) * m ≤ 2 * ((K + 1) * m) := by nlinarith
      linarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hDpos : 0 < D := by linarith
  have hF4 : 4 * F ≤ K * m := by
    have h1 : (K + 2) * (4 * F) ≤ (K + 2) * (K * m) := by
      have e : (K + 2) * (K * m) = (K * K + K) * m + K * m := by ring
      have : 0 ≤ K * m := by nlinarith
      linarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hid : D * P * Q = K * m * (P + Q - 1) := by rw [hD]; linear_combination (-1 : ℤ) * heq
  have hprod : (D * P - K * m) * (D * Q - K * m) = K * m * (4 * F) := by
    linear_combination D * hid - (K * m) * hD
  have hX : m ≤ D * P - K * m := by
    have h1 : D * (K + 2) ≤ D * P := mul_le_mul_of_nonneg_left hP hDpos.le
    have e : D * (K + 2) - K * m - m = (K + 2) * D - (K + 1) * m := by ring
    linarith
  have hY : m ≤ D * Q - K * m := by
    have h1 : D * (K + 2) ≤ D * Q := mul_le_mul_of_nonneg_left hQ hDpos.le
    have e : D * (K + 2) - K * m - m = (K + 2) * D - (K + 1) * m := by ring
    linarith
  rcases le_total (D * P - K * m) (D * Q - K * m) with hle | hle
  · exact core4_half m m1 g F K D P Q hK5 hm hmg hg hm2 hD2 hF4 hX hle hprod hsP
  · exact core4_half m m1 g F K D Q P hK5 hm hmg hg hm2 hD2 hF4 hY hle (by rw [← hprod]; ring) hsQ

/-- Third family, for any cofactor `m` and any value `F` that the equation uses: every prime of `m` above `4K`,
`4 (K+2) F + m ≤ (K^2+K) m` and `m > 2K(K+1) gcd(m, F)` (with `K = 4t+1`) leave no `p, q > 2t`. -/
theorem family3 (m F K t p q : ℕ) (hK : K = 4 * t + 1) (ht : 1 ≤ t) (hm : 0 < m)
    (hpr : ∀ r ∈ m.primeFactors, 4 * K < r) (hFc : 4 * (K + 2) * F + m ≤ (K * K + K) * m)
    (hm2 : 2 * K * (K + 1) * Nat.gcd m F < m) (hp : 2 * t < p) (hq : 2 * t < q) :
    F * (2 * p + 1) * (2 * q + 1) ≠ K * m * p * q := by
  intro h
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd m F := ⟨_, rfl⟩
  rw [← hg] at hm2
  have hg0 : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨m1, hm1⟩ : ∃ m1, m = g * m1 := by rw [hg]; exact Nat.gcd_dvd_left m F
  obtain ⟨F1, hF1⟩ : ∃ F1, F = g * F1 := by rw [hg]; exact Nat.gcd_dvd_right m F
  have hcop1 : m1.Coprime F1 := by
    have := Nat.coprime_div_gcd_div_gcd (m := m) (n := F) (by rw [← hg]; exact hg0)
    rw [← hg] at this
    have e1 : m / g = m1 := by rw [hm1]; exact Nat.mul_div_cancel_left m1 hg0
    have e2 : F / g = F1 := by rw [hF1]; exact Nat.mul_div_cancel_left F1 hg0
    rwa [e1, e2] at this
  have hmFQ : ∀ a b : ℕ, m ∣ F * ((2 * a + 1) * (2 * b + 1)) → 2 * a + 1 ≤ 4 * K → m1 ≤ 2 * b + 1 := by
    intro a b hdvd hab
    have hc : m.Coprime (2 * a + 1) := by
      by_contra hc
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hc
      have hrm : r ∣ m := dvd_trans hrd (Nat.gcd_dvd_left _ _)
      have hra : r ∣ 2 * a + 1 := dvd_trans hrd (Nat.gcd_dvd_right _ _)
      have hmem : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm.ne'⟩
      have h1 := hpr r hmem
      have h2 := Nat.le_of_dvd (by omega) hra
      omega
    have h1 : m ∣ (2 * a + 1) * (F * (2 * b + 1)) := by
      have e : (2 * a + 1) * (F * (2 * b + 1)) = F * ((2 * a + 1) * (2 * b + 1)) := by ring
      rw [e]; exact hdvd
    have h2 : m ∣ F * (2 * b + 1) := hc.dvd_of_dvd_mul_left h1
    rw [hm1, hF1, Nat.mul_assoc] at h2
    have h3 : m1 ∣ F1 * (2 * b + 1) := Nat.dvd_of_mul_dvd_mul_left hg0 h2
    exact Nat.le_of_dvd (by omega) (hcop1.dvd_of_dvd_mul_left h3)
  have hdvdP : m ∣ F * ((2 * p + 1) * (2 * q + 1)) := by
    have e : F * ((2 * p + 1) * (2 * q + 1)) = m * (K * p * q) := by
      calc F * ((2 * p + 1) * (2 * q + 1)) = F * (2 * p + 1) * (2 * q + 1) := by ring
        _ = K * m * p * q := h
        _ = m * (K * p * q) := by ring
    rw [e]; exact dvd_mul_right _ _
  have hdvdQ : m ∣ F * ((2 * q + 1) * (2 * p + 1)) := by rw [Nat.mul_comm (2 * q + 1)]; exact hdvdP
  have heqZ : 4 * (F : ℤ) * (2 * p + 1) * (2 * q + 1) =
      (K : ℤ) * m * ((2 * p + 1) - 1) * ((2 * q + 1) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at this
    linear_combination 4 * this
  have hsPZ : (2 * (p : ℤ) + 1) ≤ 4 * K → (m1 : ℤ) ≤ 2 * q + 1 := fun h' => by
    have := hmFQ p q hdvdP (by exact_mod_cast h'); exact_mod_cast this
  have hsQZ : (2 * (q : ℤ) + 1) ≤ 4 * K → (m1 : ℤ) ≤ 2 * p + 1 := fun h' => by
    have := hmFQ q p hdvdQ (by exact_mod_cast h'); exact_mod_cast this
  have hKZ : (K : ℤ) = 4 * t + 1 := by exact_mod_cast hK
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hmgZ : (m : ℤ) = g * m1 := by exact_mod_cast hm1
  have hgZ : (1 : ℤ) ≤ g := by exact_mod_cast hg0
  have hFcZ : 4 * ((K : ℤ) + 2) * F + m ≤ ((K : ℤ) * K + K) * m := by exact_mod_cast hFc
  have hm2Z : 2 * (K : ℤ) * (K + 1) * g < m := by exact_mod_cast hm2
  have hPZ : (K : ℤ) + 2 ≤ 2 * p + 1 := by
    have : (2 * t : ℤ) < p := by exact_mod_cast hp
    linarith
  have hQZ : (K : ℤ) + 2 ≤ 2 * q + 1 := by
    have : (2 * t : ℤ) < q := by exact_mod_cast hq
    linarith
  exact core4 m m1 g F K t _ _ _ htZ hKZ hmZ hmgZ hgZ hFcZ hm2Z rfl heqZ hPZ hQZ hsPZ hsQZ


/-- With `n = m p q` squarefree, the equation of the parent step is the fixed-point equation of `n`. -/
theorem squarefree_lift (m p q : ℕ) (hsq : Squarefree m) (hp : p.Prime) (hq : q.Prime)
    (hmp : m.Coprime p) (hmq : m.Coprime q) (hpq : p ≠ q)
    (heq : (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) =
      (4 * 2 ^ m.primeFactors.card + 1) * m * p * q) :
    Squarefree (m * p * q) ∧ OeisA245211.a (m * p * q) = m * p * q ∧
      (m * p * q).primeFactors.card = m.primeFactors.card + 2 := by
  have hm0 : m ≠ 0 := hsq.ne_zero
  have hpm : p ∉ m.primeFactors := fun h => by
    have := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h) hmp
    rw [Nat.coprime_self] at this; exact hp.ne_one this
  have hqm : q ∉ m.primeFactors := fun h => by
    have := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h) hmq
    rw [Nat.coprime_self] at this; exact hq.ne_one this
  have hpf : (m * p * q).primeFactors = insert p (insert q m.primeFactors) := by
    rw [Nat.primeFactors_mul (mul_ne_zero hm0 hp.ne_zero) hq.ne_zero,
      Nat.primeFactors_mul hm0 hp.ne_zero, hp.primeFactors, hq.primeFactors]
    ext x; simp only [mem_union, mem_singleton, mem_insert]; tauto
  have hpq' : p ∉ insert q m.primeFactors := by simp [hpq, hpm]
  have hcard : (m * p * q).primeFactors.card = m.primeFactors.card + 2 := by
    rw [hpf, card_insert_of_notMem hpq', card_insert_of_notMem hqm]
  have hcop : (m * p).Coprime q := Nat.Coprime.mul_left hmq ((Nat.coprime_primes hp hq).mpr hpq)
  have hsqn : Squarefree (m * p * q) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.squarefree_mul_iff.mpr ⟨hmp, hsq, hp.squarefree⟩,
      hq.squarefree⟩
  refine ⟨hsqn, ?_, hcard⟩
  set n := m * p * q with hn
  have hn0 : n ≠ 0 := hsqn.ne_zero
  obtain ⟨hs, hd⟩ := A245211Base.squarefree_product_data n.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [Nat.prod_primeFactors_of_squarefree hsqn] at hs hd
  have key : (∑ d ∈ n.divisors, d * d.divisors.card) = n * n.divisors.card + OeisA245211.a n := by
    conv_lhs => rw [← Nat.insert_self_properDivisors hn0, sum_insert Nat.self_notMem_properDivisors]
    rfl
  have hprod : (∏ r ∈ n.primeFactors, (2 * r + 1)) =
      (2 * p + 1) * ((2 * q + 1) * ∏ r ∈ m.primeFactors, (2 * r + 1)) := by
    rw [hpf, prod_insert hpq', prod_insert hqm]
  rw [hs, hprod, hd, hcard, pow_add] at key
  have e1 : (2 * p + 1) * ((2 * q + 1) * ∏ r ∈ m.primeFactors, (2 * r + 1)) =
      n * (2 ^ m.primeFactors.card * 2 ^ 2) + n := by
    rw [hn, show (2 * p + 1) * ((2 * q + 1) * ∏ r ∈ m.primeFactors, (2 * r + 1)) =
      (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) by ring, heq]; ring
  rw [e1] at key
  exact (Nat.add_left_cancel key).symm

/-- Squarefree fixed points with at least three primes have an odd count of primes that is not a prime power
(the even-count lemma of `R2` and the merged proof of `R2.H1`). -/
theorem squarefree_excluded (n : ℕ) (hs : Squarefree n) (ha : OeisA245211.a n = n)
    (h3 : 3 ≤ n.primeFactors.card) :
    Odd n.primeFactors.card ∧ ∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k := by
  rcases Nat.even_or_odd n.primeFactors.card with he | ho
  · exact (A245211Base.even_prime_product_impossible n.primeFactors
      (fun _ h => Nat.prime_of_mem_primeFactors h) h3 he
      (A245211Base.squarefree_fixed_point_product hs ha)).elim
  refine ⟨ho, ?_⟩
  intro q k hq hk hr
  have hqo : Odd q := by rw [hr] at ho; exact (Nat.odd_pow_iff hk.ne').mp ho
  exact A245211.no_squarefree_fixed_point_odd_prime_power_count hs hq hqo hk hr ha

/-- The parent case with `ω(m)` odd, at most 61, and `ω(m) + 2` not a prime power. -/
def H1 : Prop := ∀ m p q : ℕ, Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  ¬ m.Coprime (∏ r ∈ m.primeFactors, (2 * r + 1)) →
  Odd m.primeFactors.card → (∀ s k : ℕ, s.Prime → 0 < k → m.primeFactors.card + 2 ≠ s ^ k) →
  m.primeFactors.card < 63 →
  (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * 2 ^ m.primeFactors.card + 1) * m * p * q

/-- The parent case with `ω(m)` odd, at least 63, `ω(m) + 2` not a prime power, and `m` outside `family3`
(some prime at most `4K`, or `4(K+2)F + m > (K²+K)m`, or `m ≤ 2K(K+1) gcd(m, F)`). -/
def H2 : Prop := ∀ m p q : ℕ, Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  ¬ m.Coprime (∏ r ∈ m.primeFactors, (2 * r + 1)) →
  Odd m.primeFactors.card → (∀ s k : ℕ, s.Prime → 0 < k → m.primeFactors.card + 2 ≠ s ^ k) →
  63 ≤ m.primeFactors.card →
  ¬ ((∀ r ∈ m.primeFactors, 4 * (4 * 2 ^ m.primeFactors.card + 1) < r) ∧
    4 * ((4 * 2 ^ m.primeFactors.card + 1) + 2) * (∏ r ∈ m.primeFactors, (2 * r + 1)) + m ≤ ((4 * 2 ^ m.primeFactors.card + 1) * (4 * 2 ^ m.primeFactors.card + 1) + (4 * 2 ^ m.primeFactors.card + 1)) * m ∧
    2 * (4 * 2 ^ m.primeFactors.card + 1) * ((4 * 2 ^ m.primeFactors.card + 1) + 1) * Nat.gcd m (∏ r ∈ m.primeFactors, (2 * r + 1)) < m) →
  (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * 2 ^ m.primeFactors.card + 1) * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3 hnc heq
  have hm0 : 0 < m := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨hsqn, ha, hcn⟩ := squarefree_lift m p q hsq hp hq hmp hmq hpq heq
  obtain ⟨ho, hpp⟩ := squarefree_excluded (m * p * q) hsqn ha (by omega)
  rw [hcn] at ho hpp
  have ho' : Odd m.primeFactors.card := by
    rcases Nat.even_or_odd m.primeFactors.card with he | h
    · exact absurd ho (Nat.not_odd_iff_even.mpr (he.add (by decide)))
    · exact h
  by_cases hs : m.primeFactors.card < 63
  · exact h1 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3 hnc ho' hpp hs heq
  by_cases hfam : ((∀ r ∈ m.primeFactors, 4 * (4 * 2 ^ m.primeFactors.card + 1) < r) ∧
    4 * ((4 * 2 ^ m.primeFactors.card + 1) + 2) * (∏ r ∈ m.primeFactors, (2 * r + 1)) + m ≤ ((4 * 2 ^ m.primeFactors.card + 1) * (4 * 2 ^ m.primeFactors.card + 1) + (4 * 2 ^ m.primeFactors.card + 1)) * m ∧
    2 * (4 * 2 ^ m.primeFactors.card + 1) * ((4 * 2 ^ m.primeFactors.card + 1) + 1) * Nat.gcd m (∏ r ∈ m.primeFactors, (2 * r + 1)) < m)
  · exact family3 m _ _ (2 ^ m.primeFactors.card) p q rfl Nat.one_le_two_pow hm0 hfam.1 hfam.2.1 hfam.2.2
      hpgt hqgt heq
  · exact h2 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3 hnc ho' hpp (by omega) hfam heq

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1
