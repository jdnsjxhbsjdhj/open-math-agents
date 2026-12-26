import OMAStatements.S_mo_338182
import Mathlib

open OMA.S_mo_338182
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OMA.P_mo_338182

-- Euler factor argument adapted from OeisA17666.conjecture.R1.H1.R1.H2.R1.H2.R1.
theorem even_geometric_iff {p e : ℕ} (oddp : Odd p) :
    (2 ∣ ∑ i ∈ range (e + 1), p ^ i) ↔ Odd e := by
  have hcast : ((↑(∑ i ∈ range (e + 1), p ^ i) : ZMod 2)) = (↑(e + 1) : ZMod 2) := by
    push_cast
    simp [oddp.natCast_zmod_two]
  rw [← ZMod.natCast_eq_zero_iff _ 2, hcast, ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero, Nat.odd_iff]
  omega

theorem alternating_sum_zero (p : ZMod 4) (hp : p = -1) (k : ℕ) :
    (∑ i ∈ range (2 * k), p ^ i) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      ih, zero_add, pow_succ, hp]
    ring

/-- The prime with odd exponent is unique, and both that prime and its exponent
are one modulo four. -/
theorem euler_factor {n : ℕ} (hn : 1 < n) (ho : Odd n) (perfect : σ 1 n = 2 * n) :
    ∃ p ∈ n.primeFactors, p % 4 = 1 ∧ n.factorization p % 4 = 1 ∧
      ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q) := by
  let g (p : ℕ) := ∑ i ∈ range (n.factorization p + 1), p ^ i
  have product : σ 1 n = ∏ p ∈ n.primeFactors, g p := by
    simpa only [g, mul_one] using
      (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by omega : n ≠ 0))
  have odd_factor (q : ℕ) (hq : q ∈ n.primeFactors) : Odd q := by
    obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hq
    exact (Nat.odd_mul.mp (hm ▸ ho)).1
  have no4 : ¬ 4 ∣ σ 1 n := by
    rw [perfect, Nat.odd_iff] at *
    rintro ⟨k,h⟩
    omega
  have two : 2 ∣ ∏ p ∈ n.primeFactors, g p := by
    rw [← product, perfect]
    exact dvd_mul_right 2 n
  have pTwo : Prime (2 : ℕ) := Nat.prime_iff.mp Nat.prime_two
  obtain ⟨p, hp, htwo⟩ := (pTwo.dvd_finsetProd_iff g).mp two
  have hg4 : ¬ 4 ∣ g p := fun h => no4 (product.symm ▸ h.trans (dvd_prod_of_mem g hp))
  have odd_exp : Odd (n.factorization p) := (even_geometric_iff (odd_factor p hp)).mp htwo
  have primeMod : p % 4 = 1 := by
    have oddp : p % 2 = 1 := Nat.odd_iff.mp (odd_factor p hp)
    by_contra neq
    have p3 : p % 4 = 3 := by omega
    have neg : (p : ZMod 4) = -1 := by
      calc
        _ = (3 : ZMod 4) := (ZMod.natCast_eq_natCast_iff' p 3 4).mpr (by simpa using p3)
        _ = _ := by decide
    obtain ⟨k,hk⟩ := odd_exp
    have hsize : n.factorization p + 1 = 2 * (k + 1) := by omega
    apply hg4
    apply (ZMod.natCast_eq_zero_iff (g p) 4).mp
    dsimp only [g]
    push_cast
    rw [hsize]
    exact alternating_sum_zero (p : ZMod 4) neg _
  have expMod : n.factorization p % 4 = 1 := by
    have p1 : (p : ZMod 4) = 1 :=
      (ZMod.natCast_eq_natCast_iff' p 1 4).mpr (by simpa using primeMod)
    have hcast : (g p : ZMod 4) = (↑(n.factorization p + 1) : ZMod 4) := by
      dsimp only [g]
      push_cast
      simp [p1]
    have hc := (ZMod.natCast_eq_natCast_iff' (g p) (n.factorization p + 1) 4).mp hcast
    have h2 := Nat.dvd_iff_mod_eq_zero.mp htwo
    have hn4 := fun h : g p % 4 = 0 => hg4 (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  refine ⟨p,hp,primeMod,expMod,?_⟩
  intro q hq hne
  by_contra he
  have hq2 : 2 ∣ g q :=
    (even_geometric_iff (odd_factor q hq)).mpr (Nat.not_even_iff_odd.mp he)
  have tail : 2 ∣ ∏ r ∈ n.primeFactors.erase p, g r :=
    hq2.trans (dvd_prod_of_mem g (mem_erase.mpr ⟨hne,hq⟩))
  have four : 4 ∣ (∏ r ∈ n.primeFactors.erase p, g r) * g p :=
    mul_dvd_mul tail htwo
  apply no4
  rw [product, ← prod_erase_mul _ g hp]
  exact four

theorem euler_form {n : ℕ} (hn : 1 < n) (ho : Odd n) (perf : σ 1 n = 2 * n) :
    ∃ p a m : ℕ, p.Prime ∧ p % 4 = 1 ∧ a % 4 = 1 ∧ ¬ p ∣ m ∧ n = p ^ a * m ^ 2 := by
  obtain ⟨p,hp,hpm,hem,heven⟩ := euler_factor hn ho perf
  let s := n.primeFactors.erase p
  let m := ∏ q ∈ s, q ^ (n.factorization q / 2)
  have prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have square : m ^ 2 = ∏ q ∈ s, q ^ n.factorization q := by
    rw [show m = ∏ q ∈ s, q ^ (n.factorization q / 2) by rfl, ← Finset.prod_pow]
    apply prod_congr rfl
    intro q hq
    obtain ⟨hne,hqn⟩ := mem_erase.mp hq
    rw [← pow_mul]
    congr 1
    have ev := Nat.even_iff.mp (heven q hqn hne)
    omega
  have factor : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0))
  have coprimePrime : ¬ p ∣ m := by
    intro h
    obtain ⟨q,hq,hd⟩ := ((Nat.prime_iff.mp prime).dvd_finsetProd_iff
      (fun q => q ^ (n.factorization q / 2))).mp h
    obtain ⟨hnq,hqn⟩ := mem_erase.mp hq
    have qprime := Nat.prime_of_mem_primeFactors hqn
    exact hnq ((Nat.prime_dvd_prime_iff_eq prime qprime).mp (prime.dvd_of_dvd_pow hd)).symm
  refine ⟨p,n.factorization p,m,prime,hpm,hem,coprimePrime,?_⟩
  rw [square, mul_comm, show s = n.primeFactors.erase p by rfl, prod_erase_mul _ _ hp, factor]

theorem geometric_bound (p e c : ℕ) (hc : 2 ≤ c) (hp : c + 1 ≤ p) :
    c * (∑ i ∈ range (e + 1), p ^ i) ≤ (c + 1) * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, pow_succ, mul_add]
    have h := Nat.mul_le_mul_right (p ^ e) hp
    nlinarith

theorem three_factors {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors)
    (q5 : 5 ≤ q) (p3 : ∀ p ∈ n.primeFactors, 3 ≤ p) (hs : σ 1 n = 2 * n) :
    3 ≤ n.primeFactors.card := by
  let S := n.primeFactors.erase q
  let E (p : ℕ) := p ^ n.factorization p
  let G (p : ℕ) := ∑ i ∈ range (n.factorization p + 1), p ^ i
  have hprod : (∏ p ∈ S, E p) * E q = n := by
    rw [show S = n.primeFactors.erase q by rfl, prod_erase_mul _ _ hq]
    simpa only [E, Nat.support_factorization, Finsupp.prod] using
      Nat.prod_factorization_pow_eq_self hn
  have hsum : (∏ p ∈ S, G p) * G q = 2 * n := by
    rw [show S = n.primeFactors.erase q by rfl, prod_erase_mul _ _ hq, ← hs]
    simpa only [G, mul_one] using
      (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn).symm
  by_contra! h
  have hcard : S.card ≤ 1 := by dsimp [S]; rw [card_erase_of_mem hq]; omega
  have hS : 2 * (∏ p ∈ S, G p) ≤ 3 * (∏ p ∈ S, E p) := by
    rcases eq_empty_or_nonempty S with he | he
    · simp [he]
    · obtain ⟨p, hp⟩ := card_le_one_iff_subset_singleton.mp hcard
      have hmem : p ∈ S := by
        obtain ⟨a, ha⟩ := he
        have hap := hp ha
        simpa using (show a = p from mem_singleton.mp hap) ▸ ha
      have hsing : S = {p} := Subset.antisymm hp (singleton_subset_iff.mpr hmem)
      simpa only [hsing, prod_singleton, G, E] using
        geometric_bound p (n.factorization p) 2 (by decide) (p3 p (mem_erase.mp hmem).2)
  have hQ : 4 * G q ≤ 5 * E q := geometric_bound q _ 4 (by decide) q5
  have hmul := Nat.mul_le_mul hS hQ
  rw [show 2 * (∏ p ∈ S, G p) * (4 * G q) = 8 * ((∏ p ∈ S, G p) * G q) by ring,
    show 3 * (∏ p ∈ S, E p) * (5 * E q) = 15 * ((∏ p ∈ S, E p) * E q) by ring,
    hprod, hsum] at hmul
  omega

theorem odd_sum_bound {s : Finset ℕ} {t : ℕ}
    (ht : Odd t) (hs : ∀ d ∈ s, Odd d ∧ d < t) :
    ∑ d ∈ s, d ≤ ((t - 1) / 2) ^ 2 := by
  let k := (t - 1) / 2
  let f (i : ℕ) := 2 * i + 1
  have hsub : s ⊆ (range k).image f := by
    intro d hd
    obtain ⟨a, ha⟩ := (hs d hd).1
    have hlt := (hs d hd).2
    have hto := Nat.odd_iff.mp ht
    exact mem_image.mpr ⟨a, mem_range.mpr (by dsimp [k]; omega), ha.symm⟩
  calc
    ∑ d ∈ s, d ≤ ∑ d ∈ (range k).image f, d := sum_le_sum_of_subset hsub
    _ = k ^ 2 := by
      rw [sum_image (fun i _ j _ hij => by dsimp [f] at hij; omega)]
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; dsimp [f]; ring

theorem sum_insert_le {s t : Finset ℕ} {x : ℕ}
    (h : s ⊆ t) (hx : x ∈ t) (hn : x ∉ s) :
    (∑ d ∈ s, d) + x ≤ ∑ d ∈ t, d := by
  simpa [sum_insert hn, add_comm] using
    (sum_le_sum_of_subset (insert_subset hx h) :
      (∑ d ∈ insert x s, d) ≤ ∑ d ∈ t, d)

end OMA.P_mo_338182

open OMA.P_mo_338182

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_338182.main := by
  intro n ⟨ho, hn, hs⟩
  have n0 : n ≠ 0 := hn.ne'
  have n1 : 1 < n := by
    by_contra! h
    have : n = 1 := by omega
    subst n
    norm_num at hs
  have sig : σ 1 n = 2 * n := (sigma_one_apply n).trans hs
  obtain ⟨q, hq, hq4, he4, hev⟩ := euler_factor n1 ho sig
  have pp {p} (hp : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have od {d} (hd : d ∣ n) : Odd d := by
    obtain ⟨a, rfl⟩ := hd
    exact (Nat.odd_mul.mp ho).1
  have p3 (p) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
    have := (pp hp).two_le
    have := Nat.odd_iff.mp (od (Nat.dvd_of_mem_primeFactors hp))
    omega
  have card3 := three_factors n0 hq (by have := p3 q hq; omega) p3 sig
  obtain ⟨p, e, m, hp, hp4, he, hpm, hnm⟩ := euler_form n1 ho sig
  have form : ∃ q k m : ℕ, q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ Nat.Coprime q m ∧
      n = q ^ k * m ^ 2 := ⟨p, e, m, hp, hp4, he, hp.coprime_iff_not_dvd.mpr hpm, hnm⟩
  have mod4 : n % 4 = 1 := by
    have hm := Nat.odd_iff.mp (od (by rw [hnm, pow_two]; exact ⟨p ^ e * m, by ring⟩ : m ∣ n))
    rw [hnm, Nat.mul_mod, Nat.pow_mod, hp4, one_pow, Nat.pow_mod m]
    rcases Nat.odd_mod_four_iff.mp hm with h | h <;> rw [h] <;> decide
  have er (x : ℕ) : 1 < (n.primeFactors.erase x).card := by
    by_cases hx : x ∈ n.primeFactors
    · rw [card_erase_of_mem hx]; omega
    · rw [erase_eq_of_notMem hx]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (er q)
  have haN := (mem_erase.mp ha).2
  have hbN := (mem_erase.mp hb).2
  have pair15 : 15 ≤ a * b := by
    have h1 := p3 a haN
    have h2 := p3 b hbN
    have h3 := Nat.odd_iff.mp (od (Nat.dvd_of_mem_primeFactors haN))
    have h4 := Nat.odd_iff.mp (od (Nat.dvd_of_mem_primeFactors hbN))
    rcases lt_or_gt_of_ne hab with h | h
    · exact Nat.le_trans (Nat.mul_le_mul h1 (by omega : 5 ≤ b)) (le_refl _)
    · simpa [mul_comm a b] using (Nat.mul_le_mul h2 (by omega : 5 ≤ a))
  have ex1 {x} (hx : x ∈ n.primeFactors) : 1 ≤ n.factorization x := by
    have : n.factorization x ≠ 0 :=
      Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hx)
    omega
  let extra (x : ℕ) := if x ∈ ({a,b} : Finset ℕ) then x else 1
  have extraProd : (∏ x ∈ n.primeFactors, extra x) = a * b := by
    simp only [extra, prod_ite, prod_const_one, mul_one, filter_mem_eq_inter]
    rw [inter_eq_right.mpr (insert_subset haN (singleton_subset_iff.mpr hbN))]
    simp [hab]
  have bigRad : 15 * rad n ≤ n := calc
    15 * rad n ≤ (a * b) * rad n := Nat.mul_le_mul_right _ pair15
    _ = ∏ x ∈ n.primeFactors, extra x * x := by rw [prod_mul_distrib, extraProd]; rfl
    _ ≤ ∏ x ∈ n.primeFactors, x ^ n.factorization x := by
      apply prod_le_prod'
      intro x hx
      dsimp [extra]
      split_ifs with h
      · have hx' : x = a ∨ x = b := by simpa using h
        have hq' : x ≠ q := by
          rcases hx' with rfl | rfl
          · exact (mem_erase.mp ha).1
          · exact (mem_erase.mp hb).1
        have he := Nat.even_iff.mp (hev x hx hq')
        rw [← pow_two]
        exact pow_le_pow_right₀ (by have := p3 x hx; omega) (by have := ex1 hx; omega)
      · simpa using (pow_le_pow_right₀ (by have := p3 x hx; omega)
          (ex1 hx) : x ^ 1 ≤ x ^ n.factorization x)
    _ = n := by simpa only [Nat.support_factorization, Finsupp.prod] using
      Nat.prod_factorization_pow_eq_self n0
  have gr : gpf n ∈ n.primeFactors := by
    simpa [gpf] using (sup_mem_of_nonempty (f := id) (show n.primeFactors.Nonempty from ⟨q,hq⟩))
  have gd := Nat.dvd_of_mem_primeFactors gr
  have rd : rad n ∣ n := Nat.prod_primeFactors_dvd n
  have rp : 0 < rad n := Finset.prod_pos fun p hp => (pp hp).pos
  have rn : rad n < n := by omega
  have glr : gpf n < rad n := by
    obtain ⟨x, hx, _, _, _⟩ := one_lt_card.mp (er (gpf n))
    have hprod : 1 < ∏ x ∈ n.primeFactors.erase (gpf n), x :=
      (one_lt_prod_iff_of_one_le (fun i hi => (pp (mem_erase.mp hi).2).one_lt.le)).mpr
        ⟨x, hx, (pp (mem_erase.mp hx).2).one_lt⟩
    rw [rad, ← prod_erase_mul _ (fun x : ℕ => x) gr]
    exact lt_mul_of_one_lt_left (pp gr).pos hprod
  let A := n.divisors.filter (· < gpf n)
  let B := n.divisors.filter (· < rad n)
  have grB : gpf n ∈ B := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨gd, n0⟩, glr⟩
  have gA : gpf n ∉ A := by simp [A]
  have rB : rad n ∉ B := by simp [B]
  have A_B : A ⊆ B := fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans glr⟩
  have B_P : B ⊆ n.properDivisors := fun x hx => Nat.mem_properDivisors.mpr
    ⟨Nat.dvd_of_mem_divisors (mem_filter.mp hx).1, (mem_filter.mp hx).2.trans rn⟩
  have R_P : rad n ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨rd, rn⟩
  have SP : (∑ d ∈ n.properDivisors, d) = n := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
    omega
  have g_r : g n + gpf n ≤ r n := sum_insert_le A_B grB gA
  have r_n : r n + rad n ≤ n := (sum_insert_le B_P R_P rB).trans_eq SP
  refine ⟨form, mod4, card3, glr, bigRad, ?_, ?_, by omega, ?_, ?_, r_n, g_r⟩
  · let C := n.primeFactors.filter (· < gpf n)
    have hC : C ⊆ A := fun p hp => mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1, n0⟩,
        (mem_filter.mp hp).2⟩
    rw [add_comm]
    exact sum_insert_le hC (mem_filter.mpr ⟨by simp [n0], (pp gr).one_lt⟩)
      (fun h => (pp (mem_filter.mp h).1).ne_one rfl)
  · exact odd_sum_bound (od gd) fun d hd =>
      ⟨od (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
  · have sq : Squarefree (rad n) := by
      unfold rad
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hne => ?_)
        (fun _ hp => (pp hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pp hp) (pp hq)).mpr hne)
    have factors : (rad n).primeFactors = n.primeFactors := Nat.primeFactors_prod_primeFactors n
    have sigRad : σ 1 (rad n) = ∏ p ∈ n.primeFactors, (p + 1) := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) rp.ne', factors]
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree sq (pp hp)
        (Nat.dvd_of_mem_primeFactors (factors.symm ▸ hp))]
      simp [sum_range_succ, add_comm]
    rw [← sigRad, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.add_sub_cancel]
    exact sum_le_sum_of_subset (fun d hd => mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hd).1.trans rd, n0⟩,
        (Nat.mem_properDivisors.mp hd).2⟩)
  · exact odd_sum_bound (od rd) fun d hd =>
      ⟨od (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
