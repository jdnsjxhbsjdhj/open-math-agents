import FormalConjectures.ErdosProblems.«770»
import Mathlib

/-
# A reciprocal gcd criterion for prime exponents in Erdős problem 770

Reduction Erdos770.erdos_770.variants.three.R2. Credit: @Ethant35.

Write G(n) = gcd(2^n − 1, 3^n − 1). The new open estimate H2 asks for
unbounded reciprocal mass on squarefree n, with no rate and no individual
upper bounds on G(n). The other input H1 is a general prime-pair upper bound.
For H1, the previously accepted S496.pairCount_upper_bound gives C = 73728:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos770.erdos_770.variants.three.R1.H1.lean

For distinct primes p, the G(p) are pairwise coprime. The product over
the prime factors of n divides G(n), so a finite Euler product controls
the sum in H2. For each odd prime p with G(p) > 1, select one prime
q = 2ap + 1 dividing G(p). On 2^k ≤ p < 2^(k+1), the pair sieve controls
the sum of a⁻², since its loss of √a leaves a convergent series. Cauchy
and Chebyshev then bound the reciprocal q sum on this interval by a
constant times k^(-3/2), uniformly in the selection. This handles every
multiplier, including arbitrarily large a. Thus only primes with G(p) = 1
can cause divergence of the reciprocal gcd sum on squarefree exponents.
-/

namespace OMA.R_Erdos770_erdos_770_variants_three_R2
open Finset Filter Real Erdos770

lemma G_mono {a b : ℕ} (h : a ∣ b) :
    Nat.gcd (2^a-1) (3^a-1) ∣ Nat.gcd (2^b-1) (3^b-1) :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h))
    ((Nat.gcd_dvd_right _ _).trans (Nat.pow_sub_one_dvd_pow_sub_one 3 h))

lemma G_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.gcd (2^n-1) (3^n-1) :=
  Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.ne'))

lemma G_coprime {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    (Nat.gcd (2^p-1) (3^p-1)).Coprime (Nat.gcd (2^r-1) (3^r-1)) := by
  refine Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _)
    (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left _ _) ?_)
  rw [Nat.Coprime, Nat.pow_sub_one_gcd_pow_sub_one,
    ((Nat.coprime_primes hp hr).mpr hne).gcd_eq_one]
  decide

/-- The gcd at each prime exponent contributes a separate divisor. -/
lemma G_product {n : ℕ} (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, Nat.gcd (2^p-1) (3^p-1)) ∣ Nat.gcd (2^n-1) (3^n-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpn := hS (mem_insert_self p S)
    have hsn : S ⊆ n.primeFactors := (subset_insert p S).trans hS
    rw [prod_insert hp, mul_comm]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_left ?_)
      (ih hsn) (G_mono (Nat.dvd_of_mem_primeFactors hpn))
    intro r hr
    exact G_coprime (Nat.prime_of_mem_primeFactors (hsn hr))
      (Nat.prime_of_mem_primeFactors hpn) (fun h => hp (h ▸ hr))

/-- A common prime divisor at a prime exponent belongs to the progression
one modulo that exponent. This uses only Fermat and the gcd identity. -/
lemma shifted_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q ∣ Nat.gcd (2^p-1) (3^p-1)) : p ∣ q-1 := by
  have hd := h.trans (Nat.gcd_dvd_left _ _)
  have hnq : ¬q ∣ 2 := by
    intro hh
    have hpow := dvd_pow hh hp.ne_zero
    have h1 := Nat.dvd_sub hpow hd
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ)))] at h1
    exact hq.ne_one (Nat.dvd_one.mp h1)
  let : Fact q.Prime := ⟨hq⟩
  have hne : ((2 : ℕ) : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hF : q ∣ 2 ^ (q-1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow,
      Nat.cast_one, ZMod.pow_card_sub_one_eq_one hne, sub_self]
  have hg := Nat.dvd_gcd hd hF
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (q-1)) with he | he
  · rw [he] at hg
    exact (hq.ne_one (Nat.dvd_one.mp (by simpa using hg))).elim
  · exact he ▸ Nat.gcd_dvd_right p (q-1)

lemma squarefree_mass (X : ℕ) :
    (∑ n ∈ (Icc 1 X).filter Squarefree, ((Nat.gcd (2^n-1) (3^n-1) : ℝ))⁻¹) ≤
      ∏ p ∈ (Icc 1 X).filter Nat.Prime, (1 + ((Nat.gcd (2^p-1) (3^p-1) : ℝ))⁻¹) := by
  classical
  let S := (Icc 1 X).filter Squarefree
  let P := (Icc 1 X).filter Nat.Prime
  let w (n : ℕ) : ℝ := ((Nat.gcd (2^n-1) (3^n-1) : ℝ))⁻¹
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  have hinj : Set.InjOn Nat.primeFactors ↑S := by
    intro a ha b hb he
    have ha' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2
    have hb' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2
    rw [← ha', ← hb', he]
  have hsub : S.image Nat.primeFactors ⊆ P.powerset := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    obtain ⟨hn',hnX⟩ := mem_Icc.mp (mem_filter.mp hn).1
    refine mem_powerset.mpr fun p hpn => ?_
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hn' hd).trans hnX⟩,hp⟩
  change (∑ n ∈ S, w n) ≤ ∏ p ∈ P, (1 + w p)
  rw [prod_one_add]
  calc
    _ ≤ ∑ n ∈ S, ∏ p ∈ n.primeFactors, w p := by
      refine sum_le_sum fun n hn => ?_
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
      have hpos : 0 < ∏ p ∈ n.primeFactors, Nat.gcd (2^p-1) (3^p-1) :=
        prod_pos fun p hp => G_pos (Nat.prime_of_mem_primeFactors hp).pos
      have hd := Nat.le_of_dvd (G_pos hn') (G_product n.primeFactors (Subset.refl _))
      unfold w
      rw [prod_inv_distrib, ← Nat.cast_prod]
      exact inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hd)
    _ = ∑ t ∈ S.image Nat.primeFactors, ∏ p ∈ t, w p := (sum_image (f := fun t => ∏ p ∈ t, w p) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
      prod_nonneg fun p _ => hw p

lemma exp_majorant (X : ℕ) :
    (∑ n ∈ (Icc 1 X).filter Squarefree, ((Nat.gcd (2^n-1) (3^n-1) : ℝ))⁻¹) ≤
      Real.exp (∑ p ∈ (Icc 1 X).filter Nat.Prime, ((Nat.gcd (2^p-1) (3^p-1) : ℝ))⁻¹) := by
  refine (squarefree_mass X).trans ?_
  rw [Real.exp_sum]
  refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

lemma reciprocal_three_halves :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S : Finset ℕ, (∑ a ∈ S, 1 / ((a : ℝ) * √a)) ≤ B := by
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) * √n)) := by
    have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 1+1/2)
    refine h.congr fun n => ?_
    by_cases hn : n = 0
    · subst n; norm_num
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
  exact ⟨_,tsum_nonneg (fun _ => by positivity),fun S =>
    hsum.sum_le_tsum S (fun i _ => by positivity)⟩

/-- Group the selected multipliers by value. Their square reciprocals
absorb the loss of a square root of the multiplier in the pair sieve. -/
lemma sum_multipliers {B H : ℝ} (hH : 0 ≤ H)
    (hB : ∀ T : Finset ℕ, (∑ a ∈ T, 1 / ((a : ℝ) * √a)) ≤ B)
    (S : Finset ℕ) (a : ℕ → ℕ) (ha : ∀ p ∈ S, 0 < a p)
    (hcount : ∀ j : ℕ, 1 ≤ j → ((S.filter (fun p => a p = j)).card : ℝ) ≤ H * √j) :
    (∑ p ∈ S, (1 / (a p : ℝ))^2) ≤ H * B := by
  have hf : ∀ p ∈ S, a p ∈ S.image a := fun p hp => mem_image_of_mem a hp
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB (S.image a)) hH)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : 0 < j := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact ha p hp
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj'
  calc
    _ = ((S.filter (fun p => a p = j)).card : ℝ) * (1 / (j : ℝ))^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ H * √j * (1 / (j : ℝ))^2 :=
      mul_le_mul_of_nonneg_right (hcount j hj') (sq_nonneg _)
    _ = H * (1 / ((j : ℝ) * √j)) := by
      have hs := Real.sqrt_pos_of_pos hjR
      field_simp
      rw [Real.sq_sqrt hjR.le]

lemma dyadic_sum {B A C : ℝ} (hB0 : 0 ≤ B) (hA : 0 < A) (hC : 0 < C)
    (hB : ∀ T : Finset ℕ, (∑ a ∈ T, 1 / ((a : ℝ) * √a)) ≤ B)
    (S : Finset ℕ) (a q : ℕ → ℕ) (X k : ℕ) (hX : 0 < X) (hk : 0 < k)
    (ha : ∀ p ∈ S, 0 < a p) (hq : ∀ p ∈ S, X * a p ≤ q p)
    (hcard : (S.card : ℝ) ≤ A * X / k)
    (hcount : ∀ j : ℕ, 1 ≤ j → ((S.filter (fun p => a p = j)).card : ℝ) ≤
      (C * X / (k : ℝ)^2) * √j) :
    (∑ p ∈ S, (q p : ℝ)⁻¹) ≤ √(A*C*B) * (1 / ((k : ℝ) * √k)) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h2 := sum_multipliers (by positivity : 0 ≤ C * X / (k : ℝ)^2) hB S a ha hcount
  have h1 : (∑ p ∈ S, 1 / (a p : ℝ))^2 ≤ (A * X / k) * ((C * X / (k : ℝ)^2) * B) := by
    refine le_trans ?_ (mul_le_mul hcard h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun p => 1 / (a p : ℝ))
  have hscale : (∑ p ∈ S, 1 / (a p : ℝ)) ≤
      √(A*C*B) * (1 / ((k : ℝ) * √k)) * X := by
    apply le_of_sq_le_sq _ (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt hk'.le]
    field_simp
  calc
    _ ≤ (∑ p ∈ S, 1 / (a p : ℝ)) / X := by
      rw [sum_div]
      refine sum_le_sum fun p hp => ?_
      have h := ha p hp
      rw [div_div, mul_comm (a p : ℝ), one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hq p hp)
    _ ≤ _ := (div_le_iff₀ hx).mpr hscale

lemma absorb_remainder {y : ℝ} (hy : 1 < y) :
    y ^ (3/8 : ℝ) * (Real.log y)^2 ≤ 16 * y := by
  have hy' : 0 < y := zero_lt_one.trans hy
  have hl := Real.log_le_rpow_div hy'.le (by norm_num : (0 : ℝ) < 1 / 4)
  calc
    _ ≤ y ^ (3/8 : ℝ) * (y ^ (1/4 : ℝ) / (1/4))^2 := by
      gcongr
      exact Real.log_nonneg hy.le
    _ = 16 * y ^ (3/8 + (1/4) * (↑(2:ℕ) : ℝ) : ℝ) := by
      rw [Real.rpow_add hy', Real.rpow_mul_natCast hy'.le]
      ring
    _ ≤ 16 * y ^ (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num)) (by norm_num)
    _ = _ := by rw [Real.rpow_one]

lemma log_dyadic (k : ℕ) :
    (k : ℝ) * Real.log 2 ≤ Real.log ((2^(k+1) : ℕ) : ℝ) := by
  push_cast
  rw [Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))

lemma dyadic_prime_count :
    ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      (((2^(k+1) : ℕ).primesLE.card : ℝ)) ≤ A * (2^k : ℕ) / k := by
  have ht : Tendsto (fun k : ℕ => ((2^(k+1) : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Function.comp_def] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (tendsto_add_atTop_nat 1)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ)<1)))
  refine ⟨2 * (Real.log 4 + 1) / Real.log 2,by positivity,b+1,by omega,?_⟩
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh := hb k (by omega)
  rw [Nat.floor_natCast] at hh
  rw [Nat.primesLE_card_eq_primeCounting]
  refine hh.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) (log_dyadic k)).trans ?_)
  rw [pow_succ]
  push_cast
  exact le_of_eq (by field_simp)

lemma dyadic_pair_count {C : ℝ} (hc : 0 < C)
    (hs : ∀ a X : ℕ, 1 ≤ a → 2 ≤ X →
      (((range (X + 1)).filter (fun p => p.Prime ∧ (2 * a * p + 1).Prime)).card : ℝ) ≤
        C * √a * X / Real.log X ^ 2 + 2 * (X : ℝ) ^ (3/8 : ℝ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ k a : ℕ, 0 < k → 1 ≤ a →
      (((range (2^(k+1) + 1)).filter (fun p => p.Prime ∧ (2 * a * p + 1).Prime)).card : ℝ) ≤
        (D * (2^k : ℕ) / (k : ℝ)^2) * √a := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 * (C + 32) / (Real.log 2)^2,by positivity,?_⟩
  intro k a hk ha
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let Y := (2^(k+1) : ℕ)
  have hY : 2 ≤ Y := by
    unfold Y
    exact Nat.le_self_pow (by omega) 2
  have hy : 1 < (Y : ℝ) := by exact_mod_cast hY
  have hlog := Real.log_pos hy
  have hsq : 1 ≤ √(a:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast ha)
  refine (hs a Y ha hY).trans ?_
  calc
    _ ≤ (C + 32) * √a * (Y:ℝ) / Real.log Y ^ 2 := by
      rw [div_add' _ _ _ (by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := absorb_remainder hy
      nlinarith [mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (Y:ℝ))]
    _ ≤ (C + 32) * √a * (Y:ℝ) / ((k:ℝ) * Real.log 2)^2 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (log_dyadic k) 2)
    _ = _ := by
      unfold Y
      rw [pow_succ]
      push_cast
      field_simp

/-- Any selection of one shifted prime per large prime has uniformly
bounded reciprocal mass. There is no upper bound on the shift factor. -/
lemma shift_tail {C : ℝ} (hc : 0 < C)
    (hs : ∀ a X : ℕ, 1 ≤ a → 2 ≤ X →
      (((range (X + 1)).filter (fun p => p.Prime ∧ (2 * a * p + 1).Prime)).card : ℝ) ≤
        C * √a * X / Real.log X ^ 2 + 2 * (X : ℝ) ^ (3/8 : ℝ)) :
    ∃ M : ℕ, ∃ D : ℝ, ∀ S : Finset ℕ, ∀ a q : ℕ → ℕ,
      (∀ p ∈ S, M ≤ p ∧ p.Prime ∧ (q p).Prime ∧ 0 < a p ∧ q p = 2 * a p * p + 1) →
      (∑ p ∈ S, (q p : ℝ)⁻¹) ≤ D := by
  obtain ⟨A,hA,b,hb,hcount⟩ := dyadic_prime_count
  obtain ⟨D,hD,hpair⟩ := dyadic_pair_count hc hs
  obtain ⟨B,hB0,hB⟩ := reciprocal_three_halves
  refine ⟨2^b,√(A*D*B) * B,?_⟩
  intro S a q hS
  have hf : ∀ p ∈ S, Nat.log 2 p ∈ S.image (Nat.log 2) :=
    fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB (S.image (Nat.log 2))) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hbk : b ≤ k := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    by_contra! h
    have hlt := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    exact (hS p hp).1.not_gt hlt
  have hk0 := hb.trans_le hbk
  let T := S.filter (fun p => Nat.log 2 p = k)
  have hlow (p : ℕ) (hp : p ∈ T) : 2^k ≤ p := by
    obtain ⟨hs',he⟩ := mem_filter.mp hp
    rw [← he]
    exact Nat.pow_log_le_self _ (hS p hs').2.1.ne_zero
  have hhigh (p : ℕ) (hp : p ∈ T) : p < 2^(k+1) := by
    rw [← (mem_filter.mp hp).2]
    exact Nat.lt_pow_succ_log_self (by decide) p
  have hd (p : ℕ) (hp : p ∈ T) := (hS p (mem_filter.mp hp).1).2
  refine dyadic_sum hB0 hA hD hB T a q (2^k) k (by positivity) hk0
    (fun p hp => (hd p hp).2.2.1) ?_ ?_ ?_
  · intro p hp
    rw [(hd p hp).2.2.2]
    calc
      _ ≤ p * a p := Nat.mul_le_mul_right _ (hlow p hp)
      _ ≤ _ := by nlinarith
  · refine le_trans ?_ (hcount k hbk)
    apply Nat.cast_le.mpr
    refine card_le_card fun p hp => ?_
    exact Nat.mem_primesLE.mpr ⟨(hhigh p hp).le,(hd p hp).1⟩
  · intro j hj
    refine le_trans ?_ (hpair k j hk0 hj)
    apply Nat.cast_le.mpr
    refine card_le_card fun p hp => ?_
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_range.mpr (by have := hhigh p hp'; omega), (hd p hp').1,?_⟩
    rw [← he, ← (hd p hp').2.2.2]
    exact (hd p hp').2.1

lemma bad_parameters {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hbad : Nat.gcd (2^p-1) (3^p-1) ≠ 1) :
    ∃ a q : ℕ, q.Prime ∧ 0 < a ∧ q = 2 * a * p + 1 ∧ q ≤ Nat.gcd (2^p-1) (3^p-1) := by
  let q := (Nat.gcd (2^p-1) (3^p-1)).minFac
  have hq : q.Prime := Nat.minFac_prime hbad
  have hq2 := hq.two_le
  have hpq := shifted_prime hp hq (Nat.minFac_dvd _)
  have hqp := Nat.le_of_dvd (by omega : 0 < q-1) hpq
  have heven : 2 ∣ q-1 := by
    have := hq.eq_two_or_odd
    omega
  have hd := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.ne).mul_dvd_of_dvd_of_dvd heven hpq
  obtain ⟨a,ha⟩ := hd
  have heq : q = 2 * a * p + 1 := by
    rw [mul_right_comm]
    omega
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at heq
    simp at heq
    exact hq.ne_one heq
  exact ⟨a,q,hq,ha0,heq,Nat.minFac_le (G_pos hp.pos)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/Erdos770.erdos_770.variants.three.R1.lean#L52-L57 (via LTS Wiki)
lemma gcd_Icc_two_three (n : ℕ) :
    ((Finset.Icc 2 3).image fun i => (i ^ n - 1)).gcd id = Nat.gcd (2 ^ n - 1) (3 ^ n - 1) := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.image_insert, Finset.image_singleton, Finset.gcd_insert, Finset.gcd_singleton]
  simp only [id, normalize_eq]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/Erdos770.erdos_770.variants.three.R1.lean#L59-L71 (via LTS Wiki)
lemma h_eq_three_of_gcd_eq_one {n : ℕ} (hg : Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1) :
    h n = 3 := by
  unfold h
  apply le_antisymm
  · refine sInf_le ⟨by norm_num, ?_⟩
    simpa [gcd_Icc_two_three] using hg
  · refine le_sInf ?_
    rintro m ⟨hm, -⟩
    induction m using ENat.recTopCoe with
    | top => exact le_top
    | coe m =>
      have hm' : 2 < m := by exact_mod_cast hm
      exact_mod_cast (by omega : 3 ≤ m)

/-- A uniform upper bound for prime pairs with a given shift factor. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a X : ℕ, 1 ≤ a → 2 ≤ X →
    (((range (X + 1)).filter (fun p => p.Prime ∧ (2 * a * p + 1).Prime)).card : ℝ) ≤
      C * √a * X / Real.log X ^ 2 + 2 * (X : ℝ) ^ (3/8 : ℝ)

/-- The reciprocal gcd sum on squarefree exponents has no finite upper bound. -/
def H2 : Prop :=
  ∀ R : ℝ, ∃ X : ℕ, R <
    ∑ n ∈ (Icc 1 X).filter Squarefree, ((Nat.gcd (2^n-1) (3^n-1) : ℝ))⁻¹

/-- In fact, the two estimates force infinitely many prime exponents. -/
lemma prime_exponents (hs : H1) (hu : H2) : {p : ℕ | p.Prime ∧ h p = 3}.Infinite := by
  classical
  intro hfinite
  obtain ⟨L,hL⟩ := hfinite.exists_le
  obtain ⟨C,hc,hs⟩ := hs
  obtain ⟨M,D,hD⟩ := shift_tail hc hs
  let K := L + M + 3
  obtain ⟨X,hX⟩ := hu (Real.exp ((K:ℝ) + D))
  let P := (Icc 1 X).filter Nat.Prime
  let S := P.filter (fun p => ¬ p < K)
  let G (p : ℕ) := Nat.gcd (2^p-1) (3^p-1)
  have hlarge (p : ℕ) (hp : p ∈ S) : M ≤ p ∧ p.Prime ∧ 2 < p ∧ G p ≠ 1 := by
    obtain ⟨hp',hk⟩ := mem_filter.mp hp
    have hprime := (mem_filter.mp hp').2
    unfold K at hk
    refine ⟨by omega,hprime,by omega,?_⟩
    intro he
    have := hL p ⟨hprime,h_eq_three_of_gcd_eq_one he⟩
    omega
  have hchoose (p : ℕ) (hp : p ∈ S) := bad_parameters
    (hlarge p hp).2.1 (hlarge p hp).2.2.1 (hlarge p hp).2.2.2
  choose! a q hq using hchoose
  have htail : (∑ p ∈ S, ((G p : ℝ))⁻¹) ≤ D := by
    refine le_trans ?_ (hD S a q (fun p hp =>
      ⟨(hlarge p hp).1,(hlarge p hp).2.1,(hq p hp).1,(hq p hp).2.1,(hq p hp).2.2.1⟩))
    refine sum_le_sum fun p hp => inv_anti₀ ?_ ?_
    · exact_mod_cast (hq p hp).1.pos
    · exact_mod_cast (hq p hp).2.2.2
  have hsmall : (∑ p ∈ P with p < K, ((G p : ℝ))⁻¹) ≤ (K:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ P.filter (fun p => p < K), (1:ℝ) := by
        refine sum_le_sum fun p hp => inv_le_one_of_one_le₀ ?_
        exact_mod_cast G_pos (mem_filter.mp (mem_filter.mp hp).1).2.pos
      _ ≤ _ := by
        have hsub : P.filter (fun p => p < K) ⊆ range K :=
          fun _ hp => mem_range.mpr (mem_filter.mp hp).2
        simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  have htotal : (∑ p ∈ P, ((G p : ℝ))⁻¹) ≤ (K:ℝ) + D := by
    rw [← sum_filter_add_sum_filter_not P (fun p => p < K)]
    exact add_le_add hsmall htail
  exact hX.not_ge ((exp_majorant X).trans (Real.exp_le_exp.mpr htotal))

theorem main : H1 → H2 → type_of% @Erdos770.erdos_770.variants.three := by
  intro hs hu
  exact (prime_exponents hs hu).mono (fun _ hp => hp.2)

end OMA.R_Erdos770_erdos_770_variants_three_R2
