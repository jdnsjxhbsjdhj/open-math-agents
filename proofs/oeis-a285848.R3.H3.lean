import OMAReductions.R_oeis_a285848_R3

-- Credit: @Cameron-Lyons
/-!
A short queue of disjoint sets with geometric growth clears in a short interval.

Sifting a prefix has a uniform error much smaller than its length. In the
inclusion-exclusion recursion we charge a multiple of q only the 3/4 power
of the length divided by q. This saves enough even for a single set with
many prime factors. When there are many sets left, disjointness gives a
second lower bound for the density of admissible slots for at least one set.
Running the two estimates backwards gives a quadratic lower bound for a
queue with any survivor.
-/

namespace ShortQueue
open Finset Filter

def primes (S : Finset ℕ) : Finset ℕ :=
  insert 2 (S.biUnion Nat.primeFactors)

lemma primes_spec {S : Finset ℕ} {p : ℕ} (hp : p ∈ primes S) : p.Prime := by
  rcases mem_insert.mp hp with rfl | hp
  · exact Nat.prime_two
  obtain ⟨x, _, hx⟩ := mem_biUnion.mp hp
  exact (Nat.mem_primeFactors.mp hx).1

noncomputable def rho (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))

noncomputable def weight (q : ℕ) : ℝ := (q : ℝ) ^ (-(3:ℝ)/4)

noncomputable def amp (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + weight p)

lemma rho_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) : 0 < rho P := by
  apply prod_pos
  intro p h
  have h1 : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr h1)

lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := by unfold weight; positivity

def sift (P : Finset ℕ) (q m : ℕ) : Finset ℕ :=
  (Ioc 0 m).filter fun x => q ∣ x ∧ ∀ p ∈ P, ¬ p ∣ x

lemma sieve_insert {p q : ℕ} (P : Finset ℕ) (m : ℕ) (hpq : p.Coprime q) :
    ((sift (insert p P) q m).card : ℝ) =
      (sift P q m).card - ((sift P (p*q) m).card : ℝ) := by
  have e₁ : (sift P q m).filter (fun x => p ∣ x) = sift P (p*q) m := by
    ext x
    simp only [sift, mem_filter]
    exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,hpq.mul_dvd_of_dvd_of_dvd d b,c⟩,
      fun ⟨a,b,c⟩ => ⟨⟨a,dvd_of_mul_left_dvd b,c⟩, dvd_of_mul_right_dvd b⟩⟩
  have e₂ : (sift P q m).filter (fun x => ¬ p ∣ x) = sift (insert p P) q m := by
    ext x
    simp only [sift, mem_filter, forall_mem_insert]
    tauto
  have e := card_filter_add_card_filter_not (s := sift P q m) (fun x => p ∣ x)
  rw [e₁,e₂] at e
  rw [eq_sub_iff_add_eq, add_comm]
  exact_mod_cast e

lemma floor_error {m q : ℕ} (hq : 0 < q) :
    |((m / q : ℕ):ℝ) - (m:ℝ)/q| ≤ (m:ℝ) ^ ((3:ℝ)/4) * weight q := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hlow : ((m / q : ℕ):ℝ) ≤ (m:ℝ)/q := by
    rw [le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self m q
  have hhi : (m:ℝ)/q ≤ ((m / q : ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ hp, add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=m) hq).le
  rw [abs_of_nonpos (sub_nonpos.mpr hlow), weight, neg_div,
    Real.rpow_neg hp.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hp.le]
  rcases le_or_gt 1 ((m:ℝ)/q) with h | h
  · exact le_trans (by linarith : _ ≤ (1:ℝ)) (Real.one_le_rpow h (by norm_num))
  by_cases hm : m = 0
  · simp [hm]
  have e := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (m:ℝ)/q) h.le
    (by norm_num : (3:ℝ)/4 ≤ 1)
  rw [Real.rpow_one] at e
  exact le_trans (by have : 0 ≤ ((m/q:ℕ):ℝ) := by positivity
                     linarith) e

/-- The prefix error, with no restriction on the size of the product of the primes. -/
lemma sieve_error (P : Finset ℕ) (m q : ℕ) (hq : 0 < q)
    (hp : ∀ p ∈ P, Nat.Prime p) (hc : ∀ p ∈ P, ¬ p ∣ q) :
    |((sift P q m).card : ℝ) - (m:ℝ)/q * rho P| ≤
      (m:ℝ)^((3:ℝ)/4) * weight q * amp P := by
  induction P using Finset.induction_on generalizing q with
  | empty =>
    simpa [sift, rho, amp, Nat.Ioc_filter_dvd_card_eq_div] using floor_error (m:=m) hq
  | @insert p P hn ih =>
    rw [forall_mem_insert] at hp hc
    have hcp : p.Coprime q := hp.1.coprime_iff_not_dvd.mpr hc.1
    have h₁ := ih q hq hp.2 hc.2
    have h₂ := ih (p*q) (Nat.mul_pos hp.1.pos hq) hp.2 (by
      intro r hr h
      rcases (hp.2 r hr).dvd_mul.mp h with h | h
      · exact hn ((hp.1.dvd_iff_eq (hp.2 r hr).ne_one).mp h ▸ hr)
      · exact hc.2 r hr h)
    have hm : weight (p*q) = weight p * weight q := by
      simp only [weight, Nat.cast_mul, Real.mul_rpow (by positivity : (0:ℝ) ≤ p)
        (by positivity : (0:ℝ) ≤ q)]
    rw [sieve_insert P m hcp]
    have hr : (m:ℝ)/q * rho (insert p P) =
        (m:ℝ)/q * rho P - (m:ℝ)/(↑(p*q:ℕ)) * rho P := by
      rw [rho, prod_insert hn, Nat.cast_mul]
      unfold rho
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hr, show amp (insert p P) = (1 + weight p) * amp P from prod_insert hn]
    rw [hm] at h₂
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
    exact le_of_eq (by ring)

end ShortQueue

namespace ShortQueue
open Finset Filter Real

/-- A label set and the bound required only above the fixed cutoff b. -/
def sparse (b N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc 1 (2*N) ∧ ∀ x ∈ S, ∀ y ∈ S, b ≤ x → x < y → 3*x ≤ 2*y

lemma geometric_tail (S : Finset ℕ) (M : ℝ) (hm : 1 ≤ M)
    (hs : ∀ x ∈ S, 1 ≤ x ∧ (3:ℝ) * x ≤ 2*M)
    (hg : ∀ x ∈ S, ∀ y ∈ S, x < y → 3*x ≤ 2*y) :
    ((3:ℝ)/2)^S.card ≤ M := by
  induction S using Finset.induction_on_max generalizing M with
  | empty => simpa
  | insert a S lt ih =>
    have ha := hs a (mem_insert_self ..)
    have hn : a ∉ S := fun h => (lt a h).false
    have h₁ := ih a (by exact_mod_cast ha.1) (by
      intro x hx
      exact ⟨(hs x (mem_insert_of_mem hx)).1,
        by exact_mod_cast hg x (mem_insert_of_mem hx) a (mem_insert_self ..) (lt x hx)⟩)
      (fun x hx y hy => hg x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    rw [card_insert_of_notMem hn, pow_succ]
    linarith [ha.2]

lemma sparse_card {b N : ℕ} {S : Finset ℕ} (h : sparse b N S)
    (hN : 0 < N) :
    (S.card:ℝ) ≤ b + log (4*(N:ℝ)) / log ((3:ℝ)/2) := by
  let T := S.filter fun i => b ≤ i
  have le : (S.card:ℝ) ≤ T.card + (b:ℝ) := by
    have aux : (S.filter fun i => ¬ b ≤ i) ⊆ range b := by
      intro i hi
      exact mem_range.mpr (not_le.mp (mem_filter.mp hi).2)
    have a := card_le_card aux
    rw [card_range] at a
    have d := card_filter_add_card_filter_not (s:=S) (fun i => b ≤ i)
    have : S.card ≤ T.card + b := by unfold T; omega
    exact_mod_cast this
  have ge : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he := geometric_tail T (4*(N:ℝ)) (by linarith) (by
    intro x hx
    have hx' := mem_Icc.mp (h.1 (mem_filter.mp hx).1)
    exact ⟨hx'.1, by exact_mod_cast (show 3*x ≤ 2*(4*N) by omega)⟩)
    (by
      intro x hx y hy hxy
      exact h.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2 hxy)
  have hp := log_le_log (by positivity) he
  rw [log_pow] at hp
  have hd := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 3/2))).mpr hp
  linarith

lemma pf_card {x N : ℕ} (hx : x ∈ Icc 1 (2*N)) :
    (x.primeFactors.card : ℝ) ≤ log (4*(N:ℝ)) / log 2 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hx
  have h : 2^x.primeFactors.card ≤ 4*N := by
    refine (pow_card_le_prod x.primeFactors id 2 fun i hi =>
      (Nat.mem_primeFactors.mp hi).1.two_le).trans ?_
    exact (Nat.le_of_dvd h1 (Nat.prod_primeFactors_dvd x)).trans (by omega)
  have h' : (2:ℝ)^x.primeFactors.card ≤ 4*(N:ℝ) := by exact_mod_cast h
  have hl := log_le_log (by positivity) h'
  rw [log_pow] at hl
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hl

noncomputable def scale (N : ℕ) : ℝ := log (4*(N:ℝ))

noncomputable def cost (b : ℕ) : ℝ :=
  1 + (b + 1 / log ((3:ℝ)/2)) * (1 / log 2)

lemma cost_pos (b : ℕ) : 0 < cost b := by
  have h := log_pos (by norm_num : (1:ℝ) < 3/2)
  have h' := log_pos (by norm_num : (1:ℝ) < 2)
  unfold cost
  positivity

lemma primes_card {S : Finset ℕ} {b N : ℕ} (hs : sparse b N S)
    (hN : 0 < N) (hL : 1 ≤ scale N) :
    ((primes S).card : ℝ) ≤ cost b * scale N ^ 2 := by
  have h₀ : (primes S).card ≤ (∑ x ∈ S, x.primeFactors.card) + 1 :=
    (card_insert_le 2 (S.biUnion Nat.primeFactors)).trans
      (Nat.add_le_add_right card_biUnion_le 1)
  have h₁ : ((primes S).card : ℝ) ≤ (∑ x ∈ S, (x.primeFactors.card : ℝ)) + 1 :=
    by exact_mod_cast h₀
  have h₂ : (∑ x ∈ S, (x.primeFactors.card : ℝ)) ≤ (S.card : ℝ) * (scale N / log 2) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s:=S) (f:=fun x => (x.primeFactors.card : ℝ))
        (g:=fun _ => scale N / log 2) fun x hx => pf_card (hs.1 hx))
  have h₃ : (S.card:ℝ) ≤ (b + 1 / log ((3:ℝ)/2)) * scale N := by
    refine (sparse_card hs hN).trans ?_
    change (b:ℝ) + scale N / _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) b),
      show scale N / log ((3:ℝ)/2) = (1 / log ((3:ℝ)/2)) * scale N from by ring]
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (div_nonneg (by linarith : 0 ≤ scale N) (log_pos (by norm_num : (1:ℝ) < 2)).le)
  calc
    _ ≤ ((b:ℝ) + 1 / log ((3:ℝ)/2)) * scale N * (scale N / log 2) + 1 := by linarith
    _ ≤ ((b:ℝ) + 1 / log ((3:ℝ)/2)) * scale N * (scale N / log 2) + scale N ^ 2 := by
      nlinarith [sq_nonneg (scale N - 1)]
    _ = _ := by unfold cost; ring

end ShortQueue

namespace ShortQueue
open Finset Filter Real

lemma summable_weight_sq : Summable fun p : ℕ => weight p ^ 2 := by
  have E : (fun p : ℕ => weight p ^ 2) =
      (fun p : ℕ => (p:ℝ)^(-(3:ℝ)/4 * (↑(2:ℕ):ℝ))) := by
    funext p
    exact (Real.rpow_mul_natCast (by positivity : 0 ≤ (p:ℝ)) _ 2).symm
  rw [E]
  exact Real.summable_nat_rpow.mpr (by norm_num)

lemma scale_atTop : Tendsto scale atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))

lemma amp_uniform (b : ℕ) :
    ∀ᶠ N in atTop, ∀ S : Finset ℕ, sparse b N S →
      amp (primes S) ≤ exp (scale N / 32) := by
  have hc := cost_pos b
  obtain ⟨F,hF⟩ := summable_iff_vanishing_norm.mp summable_weight_sq
    (1/(4096*cost b)) (by positivity)
  filter_upwards [eventually_gt_atTop 0, scale_atTop.eventually (eventually_ge_atTop 1),
    scale_atTop.eventually (eventually_ge_atTop (64 * ∑ p ∈ F, weight p))] with N hN hL hF'
  intro S hs
  let P := primes S
  let T := P \ F
  have hsq : (∑ p ∈ T, weight p ^ 2) ≤ 1 / (4096 * cost b) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
      (hF T (sdiff_disjoint (t:=P) (s:=F))).le)
  have hcard : (T.card:ℝ) ≤ cost b * scale N ^ 2 := by
    refine le_trans ?_ (primes_card hs hN hL)
    exact_mod_cast card_le_card (show T ⊆ primes S from sdiff_subset)
  have cs : (∑ p ∈ T, weight p)^2 ≤ (T.card:ℝ) * ∑ p ∈ T, weight p ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) weight
  have t : ∑ p ∈ T, weight p ≤ scale N / 64 := by
    have h := cs.trans (mul_le_mul hcard hsq
      (sum_nonneg (fun i _ => sq_nonneg _)) (by positivity))
    have eq : cost b * scale N ^ 2 * (1 / (4096 * cost b)) = (scale N / 64)^2 := by
      field_simp
      ring
    rw [eq] at h
    nlinarith only [h,hL]
  have a : ∑ p ∈ P, weight p ≤ scale N / 32 := by
    have c : ∑ p ∈ P ∩ F, weight p ≤ ∑ p ∈ F, weight p :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => weight_nonneg p)
    have d : Disjoint T (P ∩ F) := sdiff_disjoint.mono_right inter_subset_right
    have u : T ∪ (P ∩ F) = P := by ext; simp [T]; tauto
    rw [← u, sum_union d]
    change 64 * (∑ p ∈ F, weight p) ≤ scale N at hF'
    linarith
  calc
    amp (primes S) ≤ ∏ p ∈ P, exp (weight p) := by
      apply Finset.prod_le_prod
      · intro p _
        exact add_nonneg zero_le_one (weight_nonneg p)
      · intro p _
        simpa [add_comm] using add_one_le_exp (weight p)
    _ ≤ _ := by rw [← Real.exp_sum]; exact exp_le_exp.mpr a

/-- The same product controls the reciprocal of the density. -/
lemma rho_mul_amp_sq (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    1 ≤ rho P * amp P ^ 2 := by
  unfold rho amp
  rw [← prod_pow, ← prod_mul_distrib]
  apply Finset.one_le_prod
  intro p h
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  have h₁ : 1 / (p:ℝ) ≤ weight p := by
    simpa [weight, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : (1:ℝ) ≤ p) (by norm_num : (-1:ℝ) ≤ -3/4)
  have ht : 1 / (p:ℝ) ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) h₂
  have h0 : 0 ≤ 1 / (p:ℝ) := by positivity
  have hr : 1 ≤ (1 - 1/(p:ℝ)) * (1 + 2 * (1/(p:ℝ))) := by
    nlinarith
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  nlinarith only [h₁,sq_nonneg (weight p)]

noncomputable def err (N : ℕ) : ℝ := exp (13 * scale N / 16)

lemma err_pos (N : ℕ) : 0 < err N := exp_pos _

lemma err_small (D : ℝ) (hd : 0 < D) :
    ∀ᶠ N in atTop, D * err N ≤ (N:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,
    scale_atTop.eventually (eventually_ge_atTop (16 * |log (4*D)|))] with N hN h
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  change 16 * |log (4*D)| ≤ scale N at h
  have he : 4*D * err N ≤ exp (scale N) := by
    rw [err, ← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity), log_exp]
    linarith [le_abs_self (log (4*D)), abs_nonneg (log (4*D))]
  rw [scale, exp_log (by positivity)] at he
  linarith

end ShortQueue

namespace ShortQueue
open Finset Filter Real

def accurate (b N : ℕ) : Prop :=
  ∀ S : Finset ℕ, sparse b N S →
    err N ≤ (N:ℝ) * rho (primes S)^2 ∧
    ∀ m : ℕ, m ≤ 4*N →
      |((sift (primes S) 1 m).card : ℝ) - m * rho (primes S)| ≤ err N / 2

lemma eventually_accurate (b : ℕ) : ∀ᶠ N in atTop, accurate b N := by
  filter_upwards [eventually_gt_atTop 0, amp_uniform b,
    scale_atTop.eventually (eventually_ge_atTop (32 * log 2))] with N hN ha hL
  intro S hs
  let P := primes S
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => primes_spec h
  have hr := rho_pos hp
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hu : amp P ≤ exp (scale N / 32) := ha S hs
  have hz : 0 ≤ amp P :=
    prod_nonneg (fun p _ => add_nonneg zero_le_one (weight_nonneg p))
  have hnp : exp (scale N) = 4*(N:ℝ) := exp_log (by positivity)
  have h₂ : 2 ≤ exp (scale N / 32) := by
    change 32 * log 2 ≤ scale N at hL
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    linarith
  constructor
  · have he : err N * exp (scale N / 32) ^ 4 ≤ (N:ℝ) := by
      have e : err N * exp (scale N / 32) ^ 4 * exp (scale N / 32) ^ 2 = 4*(N:ℝ) := by
        rw [err, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
        convert hnp using 2
        norm_num
        ring
      have e' := mul_le_mul_of_nonneg_left
        (show (4:ℝ) ≤ exp (scale N / 32) ^ 2 by nlinarith)
        (show 0 ≤ err N * exp (scale N / 32) ^ 4 by have := err_pos N; positivity)
      linarith only [e,e']
    have e₁ : 1 ≤ rho P * exp (scale N / 32) ^ 2 :=
      (rho_mul_amp_sq P hp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu 2) hr.le)
    calc
      _ ≤ err N * (rho P * exp (scale N / 32)^2)^2 := by
        exact le_mul_of_one_le_right (err_pos N).le (one_le_pow₀ e₁)
      _ = err N * exp (scale N / 32)^4 * rho P^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (sq_nonneg _)
  · intro m hm
    have e := sieve_error P m 1 Nat.one_pos hp (fun p h => (hp p h).not_dvd_one)
    have hw : weight 1 = 1 := by simp [weight]
    rw [Nat.cast_one, div_one, hw, mul_one] at e
    have h₁ : (m:ℝ)^((3:ℝ)/4) ≤ exp (scale N * (3/4)) := by
      rw [scale, ← Real.rpow_def_of_pos (by positivity)]
      apply rpow_le_rpow (by positivity) _ (by norm_num)
      exact_mod_cast hm
    refine e.trans ((mul_le_mul h₁ hu hz (exp_pos _).le).trans ?_)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity)) (le_of_eq ?_)
    rw [← exp_add, ← exp_add, err]
    congr 1
    ring

/-- For the odd primes, the squared factors telescope even if every odd
integer is included. Reserve a separate factor of 1/4 for two. -/
lemma small_density (P : Finset ℕ) (R : ℕ) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ (p = 2 ∨ p ≤ R)) :
    1 ≤ 4 * (R:ℝ) * rho P ^ 2 := by
  induction P using Finset.induction_on_max generalizing R with
  | empty =>
    have h : (1:ℝ) ≤ R := by exact_mod_cast hr
    simp only [rho, prod_empty, one_pow, mul_one]
    linarith
  | insert p P lt ih =>
    rw [forall_mem_insert] at hp
    have hn : p ∉ P := fun h => (lt _ h).false
    have eq : rho (insert p P) = (1 - 1 / (p:ℝ)) * rho P := prod_insert hn
    by_cases h2 : p = 2
    · have e : P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have h := (hp.2 a ha).1.two_le
        have h' := lt a ha
        omega
      rw [eq,e,h2]
      have h : (1:ℝ) ≤ R := by exact_mod_cast hr
      norm_num [rho]
      linarith
    have hodd := hp.1.1.odd_of_ne_two h2
    have h3 : 3 ≤ p := by have := hp.1.1.two_le; omega
    have prev := ih (p-2) (by omega) (by
      intro x hx
      refine ⟨(hp.2 x hx).1, or_iff_not_imp_left.mpr ?_⟩
      intro hx2
      obtain ⟨a,ha⟩ := hodd
      obtain ⟨c,hc⟩ := (hp.2 x hx).1.odd_of_ne_two hx2
      have := lt x hx
      omega)
    have hpr : (p:ℝ) ≤ R := by exact_mod_cast hp.1.2.resolve_left h2
    have hpos : (0:ℝ) < p := by exact_mod_cast hp.1.1.pos
    have hl : ((p-2:ℕ):ℝ) ≤ (R:ℝ) * (1 - 1 / (p:ℝ)) ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hpr (sq_nonneg _))
      rw [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat]
      field_simp
      nlinarith
    rw [eq]
    refine prev.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (rho P))]

lemma tail_prod (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    1 - (∑ p ∈ P, 1 / (p:ℝ)) ≤ rho P := by
  induction P using Finset.induction_on with
  | empty => simp [rho]
  | @insert p P hn ih =>
    rw [forall_mem_insert] at hp
    have h2 : (1:ℝ) < p := by exact_mod_cast hp.1.one_lt
    have h0 : 0 ≤ 1 - 1 / (p:ℝ) := by
      have := (div_lt_one (by linarith : 0 < (p:ℝ))).mpr h2
      linarith
    have he : rho (insert p P) = (1 - 1/(p:ℝ)) * rho P := prod_insert hn
    rw [he,sum_insert hn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hp.2) h0)
    have hs : 0 ≤ ∑ q ∈ P, 1 / (q:ℝ) := sum_nonneg fun _ _ => by positivity
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 1 / (p:ℝ)) hs]

lemma density_from_tail {R : ℕ} (hr : 1 ≤ R) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : (∑ p ∈ P with R < p, 1 / (p:ℝ)) ≤ 1/2) :
    1 ≤ 16 * (R:ℝ) * rho P ^ 2 := by
  let A := P.filter fun p => ¬ R < p
  let B := P.filter fun p => R < p
  have hA := small_density A R hr (by
    intro p h
    exact ⟨hp p (mem_filter.mp h).1, Or.inr (le_of_not_gt (mem_filter.mp h).2)⟩)
  have hB : (1:ℝ)/2 ≤ rho B := by
    refine le_trans ?_ (tail_prod B fun p h => hp p (mem_filter.mp h).1)
    unfold B
    linarith
  have hmul : rho B * rho A = rho P :=
    prod_filter_mul_prod_filter_not P (fun p => R < p) (fun p => 1 - 1 / (p:ℝ))
  rw [← hmul]
  have hsq : (1:ℝ) ≤ 4 * rho B ^ 2 := by nlinarith
  calc
    _ ≤ 4 * (R:ℝ) * rho A ^ 2 * (4 * rho B ^ 2) := one_le_mul_of_one_le_of_one_le hA hsq
    _ = _ := by ring

/-- A telescoping bound for the reciprocal squares. -/
lemma tail_series (R M : ℕ) (hr : 1 ≤ R) :
    (∑ p ∈ Ioc R M, 1 / (p:ℝ)^2) ≤ 1 / (R:ℝ) := by
  by_cases h : R ≤ M
  · have stronger (j : ℕ) (hj : R ≤ j) :
        (∑ p ∈ Ioc R j, 1 / (p:ℝ)^2) ≤ 1 / (R:ℝ) - 1 / (j:ℝ) := by
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj he =>
        have h0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
        have e : Ioc R (j+1) = insert (j+1) (Ioc R j) := by
          ext x; simp; omega
        rw [e, sum_insert (by simp)]
        have d : 1 / ((↑(j+1:ℕ):ℝ))^2 ≤ 1/(j:ℝ) - 1/((↑(j+1:ℕ):ℝ)) := by
          rw [Nat.cast_add_one]
          field_simp
          linarith
        linarith
    exact (stronger M h).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega : M ≤ R),sum_empty]
    positivity

lemma hits_prime {N p : ℕ} {U : Finset ℕ} {S : ℕ → Finset ℕ}
    (hs : ∀ i ∈ U, S i ⊆ Icc 1 (2*N))
    (hd : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (S i) (S j)) (hp : 2 < p) :
    (U.filter (fun i => p ∈ primes (S i))).card ≤ 2*N / p := by
  let V := U.filter fun i => p ∈ primes (S i)
  have hit : ∀ i ∈ V, ∃ x, x ∈ S i ∧ p ∣ x := by
    intro i hi
    have hm := (mem_filter.mp hi).2
    rcases mem_insert.mp hm with he | hm
    · omega
    obtain ⟨x,hx,hp'⟩ := mem_biUnion.mp hm
    exact ⟨x,hx,(Nat.mem_primeFactors.mp hp').2.1⟩
  choose! f hf using hit
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply card_le_card_of_injOn f
  · intro i hi
    have h := mem_Icc.mp (hs i (mem_filter.mp hi).1 (hf i hi).1)
    exact mem_filter.mpr ⟨mem_Ioc.mpr h, (hf i hi).2⟩
  · intro i hi j hj e
    by_contra h
    exact (Finset.disjoint_left.mp
      (hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h)) (hf i hi).1
      (by rw [e]; exact (hf j hj).1)

lemma tail_sum {N R : ℕ} {U : Finset ℕ} {S : ℕ → Finset ℕ}
    (hr : 2 ≤ R) (hs : ∀ i ∈ U, S i ⊆ Icc 1 (2*N))
    (hd : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (S i) (S j)) :
    (∑ i ∈ U, ∑ p ∈ primes (S i) with R < p, 1 / (p:ℝ)) ≤
      (2*(N:ℝ)) * (1 / (R:ℝ)) := by
  have e (i : ℕ) (hi : i ∈ U) :
      ((primes (S i)).filter fun p => R < p) =
        (Ioc R (2*N)).filter fun p => p ∈ primes (S i) := by
    ext p
    simp only [mem_filter, mem_Ioc]
    refine ⟨fun h => ⟨⟨h.2,?_⟩,h.1⟩, fun h => ⟨h.2,h.1.1⟩⟩
    obtain ⟨h1,h2⟩ := h
    rcases mem_insert.mp h1 with rfl | h1
    · omega
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp h1
    have h3 := mem_Icc.mp (hs i hi hx)
    exact (Nat.le_of_dvd h3.1 (Nat.mem_primeFactors.mp hp).2.1).trans h3.2
  calc
    _ = ∑ i ∈ U, ∑ p ∈ Ioc R (2*N),
          if p ∈ primes (S i) then 1 / (p:ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [e i hi,sum_filter]
    _ = ∑ p ∈ Ioc R (2*N), ∑ i ∈ U,
          if p ∈ primes (S i) then 1 / (p:ℝ) else 0 := sum_comm
    _ ≤ ∑ p ∈ Ioc R (2*N), 2*(N:ℝ) * (1 / (p:ℝ)^2) := by
      apply sum_le_sum
      intro p hv
      have h2 : 2 < p := lt_of_le_of_lt hr (mem_Ioc.mp hv).1
      have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h' := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mp (hits_prime hs hd h2)
      have h'' : ((U.filter fun i => p ∈ primes (S i)).card : ℝ) * (p:ℝ) ≤ 2*(N:ℝ) :=
        by exact_mod_cast h'
      field_simp
      linarith
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_series R (2*N) (by omega)) (by positivity)

/-- Some set in every disjoint family has density at least a constant
times the square root of the relative size of the family. -/
lemma choose_set {N : ℕ} {U : Finset ℕ} {S : ℕ → Finset ℕ}
    (hu : U.Nonempty) (hc : U.card ≤ N)
    (hs : ∀ i ∈ U, S i ⊆ Icc 1 (2*N))
    (hd : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (S i) (S j)) :
    ∃ i ∈ U, (U.card : ℝ) ≤ 144 * N * rho (primes (S i)) ^ 2 := by
  let R := 8*N / U.card + 1
  have he := card_pos.mpr hu
  have hr : 2 ≤ R := by
    have : 1 ≤ 8*N / U.card := (Nat.le_div_iff_mul_le he).mpr (by omega)
    omega
  have hq : (8:ℝ)*N ≤ R*(U.card : ℝ) := by
    exact_mod_cast (show 8*N ≤ R*U.card from by
      unfold R; rw [add_mul,one_mul]; exact (Nat.lt_div_mul_add he).le)
  have hq' : (R:ℝ)*U.card ≤ 9*N := by
    exact_mod_cast (show R*U.card ≤ 9*N from by
      unfold R; rw [add_mul,one_mul]; have := Nat.div_mul_le_self (8*N) U.card; omega)
  have hp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hh : (∑ i ∈ U, ∑ p ∈ primes (S i) with R < p, 1/(p:ℝ)) ≤
      ∑ _i ∈ U, (1:ℝ)/2 := by
    refine (tail_sum hr hs hd).trans ?_
    rw [sum_const,nsmul_eq_mul]
    field_simp
    nlinarith
  obtain ⟨i,hi,ht⟩ := exists_le_of_sum_le hu hh
  have h₁ := density_from_tail (by omega : 1 ≤ R) (primes (S i))
    (fun _ h => primes_spec h) ht
  refine ⟨i,hi,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_right hq' (sq_nonneg (rho (primes (S i))))]

structure Queue (b N T t d : ℕ) (U S : ℕ → Finset ℕ) : Prop where
  length_le : T ≤ N
  offset : t ≤ N
  bit : d ≤ 1
  size : (U 0).card ≤ N
  inside : ∀ i ∈ U 0, S i ⊆ Icc 1 (2*N)
  sep : ∀ i ∈ U 0, ∀ j ∈ U 0, i ≠ j → Disjoint (S i) (S j)
  parity : ∀ i ∈ U 0, ∀ x ∈ S i, d = 0 → Odd x
  growth : ∀ i ∈ U 0, ∀ x ∈ S i, ∀ y ∈ S i, b ≤ x → x < y → 3*x ≤ 2*y
  shrinking : ∀ r < T, U (r+1) ⊆ U r
  serves : ∀ r < T, ∀ i ∈ U (r+1), (∀ x ∈ S i, Nat.Coprime (2*(t+r+1)-d) x) →
    (U (r+1)).card < (U r).card

variable {b N T t d : ℕ} {U S : ℕ → Finset ℕ}

lemma Queue.sub (Q : Queue b N T t d U S) {r s : ℕ} (h : r ≤ s) (hs : s ≤ T) :
    U s ⊆ U r := by
  induction s, h using Nat.le_induction with
  | base => exact fun _ hi => hi
  | succ s h ih =>
    exact fun _ hi => ih (by omega) (Q.shrinking s (by omega) hi)

/-- In both cases we count odd sifted integers. For even slots the value
we sift is half the slot, while for odd slots we sift the value itself. -/
def cut (t d r : ℕ) : ℕ := (d+1)*(t+r)

lemma Queue.cut_bound (Q : Queue b N T t d U S) {r : ℕ} (hr : r ≤ T) :
    cut t d r ≤ 4*N := by
  have := Q.bit
  have := Q.offset
  have := Q.length_le
  unfold cut
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> omega

lemma sieve_move (P : Finset ℕ) (htwo : 2 ∈ P) (r t d : ℕ) (hd : d ≤ 1)
    {y : ℕ} (hy : y ∈ sift P 1 (cut t d (r+1)))
    (hn : y ∉ sift P 1 (cut t d r)) :
    y = (d+1)*(t+r+1)-d := by
  obtain ⟨a,h⟩ := mem_filter.mp hy
  have h₁ := mem_Ioc.mp a
  have h₂ : cut t d r < y := by
    by_contra! h'
    exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁.1,h'⟩,h⟩)
  have h₃ := h.2 2 htwo
  unfold cut at *
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> omega

lemma Queue.step (Q : Queue b N T t d U S) (r : ℕ) (hr : r < T)
    {i : ℕ} (hi : i ∈ U (r+1)) :
    (sift (primes (S i)) 1 (cut t d (r+1))).card + (U (r+1)).card ≤
      (sift (primes (S i)) 1 (cut t d r)).card + (U r).card := by
  let P := primes (S i)
  let A := sift P 1 (cut t d r)
  let B := sift P 1 (cut t d (r+1))
  change B.card + (U (r+1)).card ≤ A.card + (U r).card
  by_cases h : B ⊆ A
  · exact Nat.add_le_add (card_le_card h) (card_le_card (Q.shrinking r hr))
  obtain ⟨y,hy,hny⟩ := not_subset.mp h
  have h2 : 2 ∈ P := mem_insert_self ..
  have eq := sieve_move P h2 r t d Q.bit hy hny
  have hsub : B ⊆ insert y A := by
    intro z hz
    by_cases hza : z ∈ A
    · exact mem_insert_of_mem hza
    exact mem_insert.mpr (Or.inl ((sieve_move P h2 r t d Q.bit hz hza).trans eq.symm))
  have hcard := (card_le_card hsub).trans (card_insert_le y A)
  have h0 := Q.sub (Nat.zero_le _) (show r+1 ≤ T by omega) hi
  have drop := Q.serves r hr i hi (by
    intro x hx
    have hx0 := (mem_Icc.mp (Q.inside i h0 hx)).1
    have hc : Nat.Coprime y x := by
      apply Nat.coprime_of_dvd'
      intro p hp hpy hpx
      have hm : p ∈ P := mem_insert_of_mem
        (mem_biUnion.mpr ⟨x,hx,Nat.mem_primeFactors.mpr ⟨hp,hpx,by omega⟩⟩)
      exact ((mem_filter.mp hy).2.2 p hm hpy).elim
    rcases Nat.eq_zero_or_pos d with he | hd
    · have ey : 2*(t+r+1)-d = 2*y := by subst d; omega
      rw [ey]
      exact (Nat.coprime_two_left.mpr (Q.parity i h0 x hx he)).mul_left hc
    · have he : d = 1 := by have := Q.bit; omega
      rwa [show 2*(t+r+1)-d = y by subst d; omega])
  omega

lemma Queue.interval (Q : Queue b N T t d U S) (ha : accurate b N)
    {r s i : ℕ} (h : r ≤ s) (hs : s ≤ T) (hi : i ∈ U s) :
    ((s:ℝ) - r) * rho (primes (S i)) ≤ ((U r).card:ℝ) + err N := by
  let P := primes (S i)
  let f (j : ℕ) := (sift P 1 (cut t d j)).card
  have h₁ : f s + (U s).card ≤ f r + (U r).card := by
    induction s, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      have hj : j < T := by omega
      exact (Q.step j hj hi).trans (ih hj.le (Q.shrinking j hj hi))
  have hc : (f s:ℝ) ≤ (f r:ℝ) + (U r).card := by
    exact_mod_cast (show f s ≤ f r + (U r).card by omega)
  have h0 := Q.sub (Nat.zero_le _) hs hi
  have hh := (ha (S i) ⟨Q.inside i h0,Q.growth i h0⟩).2
  have e₁ : (cut t d s : ℝ) * rho P - err N / 2 ≤ f s := by
    linarith only [(abs_le.mp (hh _ (Q.cut_bound hs))).1,
      show (f s : ℝ) = (sift (primes (S i)) 1 (cut t d s)).card by rfl]
  have e₂ : (f r:ℝ) ≤ (cut t d r:ℝ) * rho P + err N / 2 := by
    linarith only [(abs_le.mp (hh _ (Q.cut_bound (h.trans hs)))).2,
      show (f r : ℝ) = (sift (primes (S i)) 1 (cut t d r)).card by rfl]
  have hg : (s:ℝ) - r ≤ (cut t d s:ℝ) - cut t d r := by
    unfold cut
    push_cast
    have h' : (r:ℝ) ≤ s := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) d)]
  refine (mul_le_mul_of_nonneg_right hg (rho_pos (P:=P) (fun _ h => primes_spec h)).le).trans ?_
  linarith only [e₁,e₂,hc]

lemma quadratic_step (n h j x y z : ℝ) (hn : 0 ≤ n) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hz : 0 ≤ z) (h₁ : 2*j ≤ h) (h₂ : h ≤ 3*j)
    (ih : j^2 ≤ 10000 * n * y) (bound : y ≤ 145 * n * z^2)
    (drops : (h-j)*z ≤ x) :
    h^2 ≤ 10000 * n * x := by
  have hsq : j^2 ≤ (1300*n*z)^2 := by
    refine ih.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left bound hn, sq_nonneg (n*z)]
  have hu := (sq_le_sq₀ hj (by positivity)).mp hsq
  have hu' : h ≤ 3900 * n * z := by linarith
  have hx' : h*z ≤ 2*x := by linarith [mul_le_mul_of_nonneg_right h₁ hz]
  nlinarith only [mul_le_mul_of_nonneg_left hu' hh, mul_le_mul_of_nonneg_left hx' hn,
    mul_nonneg hn (mul_nonneg hh hz)]

/-- If anyone remains at T, then h slots earlier the size of the queue
plus the sieve error was at least h² / (10000 N). Split at floor(h/2). -/
lemma Queue.backwards {b N T t d : ℕ} {U S : ℕ → Finset ℕ}
    (Q : Queue b N T t d U S) (ha : accurate b N) (hu : (U T).Nonempty)
    (h : ℕ) (ht : h ≤ T) :
    (h:ℝ)^2 ≤ 10000 * N * (((U (T-h)).card:ℝ) + err N) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have he := err_pos N
    have hv : ∀ r ≤ T, (U r).Nonempty := fun _ h => hu.mono (Q.sub h le_rfl)
    by_cases small : h ≤ 1
    · have hN : (1:ℝ) ≤ N := by
        exact_mod_cast (card_pos.mpr (hv 0 (Nat.zero_le _))).trans_le Q.size
      have hq : (1:ℝ) ≤ (U (T-h)).card := by
        exact_mod_cast card_pos.mpr (hv (T-h) (by omega))
      have h1 : (h:ℝ) ≤ 1 := by exact_mod_cast small
      have hh : (h:ℝ)^2 ≤ 1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) h]
      exact hh.trans (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    let j := h/2
    let s := T-j
    have hj : j < h := by unfold j; omega
    have hs : s ≤ T := by omega
    have sub := Q.sub (Nat.zero_le _) hs
    obtain ⟨i,hi,hp⟩ := choose_set (S:=S) (hv s hs) ((card_le_card sub).trans Q.size)
      (fun i hx => Q.inside i (sub hx))
      (fun i hx j hy => Q.sep i (sub hx) j (sub hy))
    have hi0 := sub hi
    have hq := (ha (S i) ⟨Q.inside i hi0, Q.growth i hi0⟩).1
    have hr := rho_pos (P:=primes (S i)) (fun _ h => primes_spec h)
    have hd := Q.interval ha (show T-h ≤ s by omega) hs hi
    have eq : (s:ℝ) - ↑(T-h) = (h:ℝ) - j := by
      unfold s
      rw [Nat.cast_sub (by omega : j ≤ T),Nat.cast_sub ht]
      ring
    rw [eq] at hd
    exact quadratic_step N h j _ (((U s).card:ℝ) + err N) _ (by positivity) (by positivity)
      (by positivity) hr.le
      (by exact_mod_cast (show 2*j ≤ h by unfold j; omega))
      (by exact_mod_cast (show h ≤ 3*j by unfold j; omega))
      (ih j hj (by omega)) (by linarith only [hp,hq]) hd

lemma end_estimate (k n t v e : ℝ) (hn : 0 < n)
    (ht : n ≤ 2*k*t) (hv : 160000*k^2*v ≤ n)
    (he : 160000*k^2*e ≤ n) (hb : t^2 ≤ 10000*n*(v+e)) : False := by
  have he' : 160000*k^2*(v+e) ≤ 2*n := by linarith
  have hsq := pow_le_pow_left₀ hn.le ht 2
  nlinarith only [hsq, mul_le_mul_of_nonneg_left he' hn.le,
    mul_le_mul_of_nonneg_left hb (sq_nonneg k), sq_pos_of_pos hn]

theorem clear : OMA.R_oeis_a285848_R3.H3 := by
  intro b k hk
  let D := 160000*k^2
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((eventually_accurate b).and ((err_small D (by exact_mod_cast hd)).and
      (eventually_ge_atTop k)))
  refine ⟨D,L,hd,?_⟩
  intro N t d hl ht hbit U S hsize hInside hSep hOdd hGrowth hShrink hServe
  obtain ⟨ha,he,hkN⟩ := hL N hl
  have hn := hk.trans_le hkN
  have hc : (U 0).card ≤ N :=
    (Nat.le_mul_of_pos_left _ hd).trans hsize
  have Q : Queue b N (N/k) t d U S :=
    ⟨Nat.div_le_self _ _,ht,hbit,hc,hInside,hSep,hOdd,hGrowth,hShrink,hServe⟩
  by_contra hu
  have hb := Q.backwards ha (nonempty_iff_ne_empty.mpr hu) (N/k) le_rfl
  rw [Nat.sub_self] at hb
  have hh : N ≤ 2*k*(N/k) := by
    have h₁ := Nat.lt_div_mul_add (a:=N) hk
    have h₂ := Nat.le_mul_of_pos_left k ((Nat.le_div_iff_mul_le hk).mpr
      (by simpa using hkN : 1*k ≤ N))
    nlinarith
  have hd' : (D:ℝ) = 160000*(k:ℝ)^2 := by unfold D; push_cast; rfl
  rw [hd'] at he
  have hv : (D:ℝ)*((U 0).card:ℝ) ≤ N := by exact_mod_cast hsize
  rw [hd'] at hv
  exact end_estimate k N (N/k:ℕ) (U 0).card (err N) (by positivity)
    (by exact_mod_cast hh) hv he hb

end ShortQueue

theorem OMA.solution : OMA.R_oeis_a285848_R3.H3 := ShortQueue.clear
