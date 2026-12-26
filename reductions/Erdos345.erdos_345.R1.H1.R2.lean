import OMAReductions.R_Erdos345_erdos_345_R1

/-!
A variant of the smooth-modulus argument of Fan and Pollack, "The maximal
order of the shifted-prime divisor function", §3 (arXiv:2510.14167).
We fix the length M of the multiplier interval instead of fixing the
endpoint for primes. For d a product of 32t primes at most y and M = y^(36t),
we have d ≤ (d M)^(8/17), with 8/17 < 0.4736. Thus the same multiplier
interval can be used for every modulus, with no concentration estimate for
log d. Averaging over k gives n = k times the product of the 64t primes.
-/

namespace OMA.R_Erdos345_erdos_345_R1_H1_R2

open Finset Filter

private lemma avoid (t : ℕ) (ht : 1 ≤ t) (S : Finset ℕ) (hs : S.card = 64*t)
    (F : Finset (Finset ℕ))
    (hf : 64*t * (∑ f ∈ F, 2^(64*t - f.card)) ≤ 2^(64*t)) :
    ∃ G : Finset (Finset ℕ), 2^(64*t) ≤ 64*t * G.card ∧
      ∀ D ∈ G, D ⊆ S ∧ D.card = 32*t ∧ ∀ f ∈ F, ¬ f ⊆ D := by
  let A := S.powersetCard (32*t)
  let E := F.biUnion (fun f => Icc f S)
  have hE : 64*t * E.card ≤ 2^(64*t) := by
    refine le_trans (Nat.mul_le_mul_left _ (le_trans card_biUnion_le ?_)) hf
    refine sum_le_sum fun f _ => ?_
    by_cases h : f ⊆ S
    · rw [card_Icc_finset h, hs]
    · rw [Icc_eq_empty h, card_empty]
      exact Nat.zero_le _
  have hA : 2^(64*t) ≤ 32*t * A.card := by
    have h := Nat.four_pow_lt_mul_centralBinom (32*t) (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose, show 4 = 2^2 by rfl, ← pow_mul,
      show 2 * (32*t) = 64*t by ring] at h
    dsimp [A]
    rw [card_powersetCard, hs]
    exact h.le
  refine ⟨A \ E, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left (64*t) (card_le_card_sdiff_add_card (s := A) (t := E))
    linarith
  · intro D hD
    obtain ⟨ha, he⟩ := mem_sdiff.mp hD
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ha
    exact ⟨hsub, hcard, fun f hff hfd =>
      he (mem_biUnion.mpr ⟨f, hff, mem_Icc.mpr ⟨hfd, hsub⟩⟩)⟩

private lemma common_multiplier (M L : ℕ) (hM : 0 < M) (G : Finset (Finset ℕ))
    (hG : ∀ D ∈ G, M ≤ L * ((Icc 1 M).filter
      (fun k : ℕ => Nat.Prime (k * (∏ p ∈ D, p) + 1))).card) :
    ∃ k ∈ Icc 1 M, ∃ T ⊆ G, G.card ≤ L * T.card ∧
      ∀ D ∈ T, Nat.Prime (k * (∏ p ∈ D, p) + 1) := by
  let R (k : ℕ) (D : Finset ℕ) := Nat.Prime (k * (∏ p ∈ D, p) + 1)
  let : ∀ k D, Decidable (R k D) := fun k D => inferInstanceAs (Decidable (Nat.Prime _))
  have hsum : (∑ _k ∈ Icc 1 M, G.card) ≤
      ∑ k ∈ Icc 1 M, L * (G.filter (R k)).card := by
    calc
      _ = ∑ _D ∈ G, M := by simp [Nat.card_Icc, mul_comm]
      _ ≤ ∑ D ∈ G, L * ((Icc 1 M).filter (fun k => R k D)).card :=
        sum_le_sum hG
      _ = _ := by
        simp_rw [← mul_sum]
        congr 1
        have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
            (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by simp
        simp_rw [count]
        rw [sum_comm]
  obtain ⟨k, hk, h⟩ := exists_le_of_sum_le ⟨1, mem_Icc.mpr ⟨le_rfl, hM⟩⟩ hsum
  exact ⟨k, hk, G.filter (R k), filter_subset _ _, h, fun _ hd => (mem_filter.mp hd).2⟩

private lemma many_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (k : ℕ) (hk : 0 < k) (T : Finset (Finset ℕ)) (ht : ∀ D ∈ T, D ⊆ S)
    (hp : ∀ D ∈ T, Nat.Prime (k * (∏ p ∈ D, p) + 1)) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p - 1 ∣ k * ∏ p ∈ S, p) ∧
      P.card = T.card := by
  let g (D : Finset ℕ) := k * (∏ p ∈ D, p) + 1
  refine ⟨T.image g, ?_, card_image_of_injOn ?_⟩
  · intro p h
    obtain ⟨D, hd, rfl⟩ := mem_image.mp h
    refine ⟨hp D hd, ?_⟩
    simp only [g, Nat.add_sub_cancel]
    exact mul_dvd_mul_left k (prod_dvd_prod_of_subset D S (fun p => p) (ht D hd))
  · intro D hd E he h
    have e : (∏ p ∈ D, p) = ∏ p ∈ E, p :=
      Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel h)
    have fac (U : Finset ℕ) (hu : U ∈ T) : Nat.primeFactors (∏ p ∈ U, p) = U :=
      Nat.primeFactors_prod fun p hpu => hS p (ht U hu hpu)
    exact (fac D hd).symm.trans ((congrArg Nat.primeFactors e).trans (fac E he))

private lemma polynomial_loss :
    ∀ᶠ t : ℕ in atTop, 1024 * t^3 ≤ 2^t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [(tendsto_order.mp h).2 (1/1024) (by norm_num)] with t ht
  have h' : (t : ℝ)^3 / 2^t < 1/1024 := ht
  have h'' := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp h'
  exact_mod_cast (show (1024 : ℝ) * (t : ℝ)^3 ≤ 2^t by linarith)

open Real in
private lemma threshold_bound (t y n : ℕ) (ht : 2 ≤ t) (hy : 2 ≤ y)
    (hy' : y^50 ≤ t^51) (hlo : 2^(64*t) ≤ n) (hhi : n ≤ y^(100*t)) :
    ⌊exp ((17/40 : ℝ) * log n / log (log n))⌋₊ ≤ 2^(63*t) := by
  have ht' : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hlo' : (2 : ℝ)^(64*t) ≤ n := by exact_mod_cast hlo
  have hhi' : (n : ℝ) ≤ (y : ℝ)^(100*t) := by exact_mod_cast hhi
  have hy'' : (y : ℝ)^50 ≤ (t : ℝ)^51 := by exact_mod_cast hy'
  have hn : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hlo'
  have h1 := log_le_log (by positivity) hlo'
  have h2 := log_le_log hn hhi'
  have h3 := log_le_log (by positivity) hy''
  rw [log_pow] at h1 h2
  rw [log_pow, log_pow] at h3
  push_cast at h1 h2 h3
  have hc : (69/100 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have htlog : (t : ℝ) ≤ log n := by
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) t)]
  have hlog := log_le_log (by positivity) htlog
  have hpos := log_pos ht'
  have hupper : log n ≤ 102 * (t : ℝ) * log t := by
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) t)]
  have hratio : (17/40 : ℝ) * log n / log (log n) ≤ (↑(63*t : ℕ) : ℝ) * log 2 := by
    apply (div_le_iff₀ (hpos.trans_le hlog)).mpr
    push_cast
    calc
      _ ≤ (17/40 : ℝ) * (102 * t * log t) := by gcongr
      _ ≤ 63 * (t : ℝ) * (69/100) * log t := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hpos.le]
      _ ≤ _ := by gcongr
  have he := exp_le_exp.mpr hratio
  rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)] at he
  exact Nat.floor_le_of_le (by exact_mod_cast he)

/-- A weak prime counting estimate. One can take t = u^50, y = u^51
and use Chebyshev's lower bound. The extra prime allows one omission. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ t ≥ B, ∃ y ≥ 2, y^50 ≤ t^51 ∧ 64*t + 1 ≤ Nat.primeCounting y

/-- Prime distribution for squarefree smooth moduli, allowing one exceptional
prime q and a family of forbidden sets of factors. The sum bounds the number
of subsets lost to exceptional conductors by counting all their supersets. -/
def H2 : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ y : ℕ, 2 ≤ y → y^50 ≤ t^51 →
    ∃ q : ℕ, ∃ F : Finset (Finset ℕ),
      64*t * (∑ f ∈ F, 2^(64*t - f.card)) ≤ 2^(64*t) ∧
      ∀ D ⊆ (Nat.primesLE y).erase q, D.card = 32*t → (∀ f ∈ F, ¬ f ⊆ D) →
        y^(36*t) ≤ t^2 * ((Icc 1 (y^(36*t))).filter
          (fun k : ℕ => Nat.Prime (k * (∏ p ∈ D, p) + 1))).card

theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1.H1 := by
  intro hsmall hdist B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdist.and polynomial_loss)
  obtain ⟨t, ht, y, hy, hy', hpi⟩ := hsmall (max 2 (max N B))
  have ht2 : 2 ≤ t := by omega
  obtain ⟨hd, hloss⟩ := hN t (by omega)
  obtain ⟨q, F, hf, hprog⟩ := hd y hy hy'
  have hsize : 64*t ≤ ((Nat.primesLE y).erase q).card := by
    rw [← Nat.primesLE_card_eq_primeCounting] at hpi
    by_cases hq : q ∈ Nat.primesLE y
    · have := card_erase_add_one hq
      omega
    · rw [erase_eq_of_notMem hq]
      omega
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq hsize
  have hprime (p : ℕ) (hp : p ∈ S) : p ≤ y ∧ p.Prime :=
    Nat.mem_primesLE.mp (mem_erase.mp (hs hp)).2
  obtain ⟨G, hg, hg'⟩ := avoid t (by omega) S hcard F hf
  obtain ⟨k, hk, T, hT, hcount, hp⟩ :=
    common_multiplier (y^(36*t)) (t^2) (by positivity) G (fun D hD =>
      hprog D ((hg' D hD).1.trans hs) (hg' D hD).2.1 (hg' D hD).2.2)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  obtain ⟨P, hP, hc⟩ := many_primes S (fun p h => (hprime p h).2) k hk1 T
    (fun D hD => (hg' D (hT hD)).1) hp
  let n := k * ∏ p ∈ S, p
  have hlo : 2^(64*t) ≤ n := by
    calc
      _ = ∏ _p ∈ S, 2 := by rw [prod_const, hcard]
      _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p h => (hprime p h).2.two_le
      _ ≤ n := Nat.le_mul_of_pos_left _ hk1
  have hhi : n ≤ y^(100*t) := by
    calc
      n ≤ y^(36*t) * ∏ _p ∈ S, y :=
        Nat.mul_le_mul hk2 (prod_le_prod' fun p h => (hprime p h).1)
      _ = _ := by rw [prod_const, hcard, ← pow_add, show 36*t + 64*t = 100*t by ring]
  refine ⟨n, le_trans (le_trans (by omega : B ≤ 64*t) Nat.lt_two_pow_self.le) hlo,
    P, hP, ?_⟩
  have hth := threshold_bound t y n ht2 hy hy' hlo hhi
  have hbig : 16 * 2^(63*t) ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*t*t^2 by positivity)
    calc
      _ = 1024 * t^3 * 2^(63*t) := by ring
      _ ≤ 2^t * 2^(63*t) := Nat.mul_le_mul_right _ hloss
      _ = 2^(64*t) := by rw [← pow_add, show t + 63*t = 64*t by ring]
      _ ≤ 64*t * G.card := hg
      _ ≤ _ := by rw [mul_assoc (64*t) (t^2)]; exact Nat.mul_le_mul_left _ hcount
  have hpos : 0 < 2^(63*t) := by positivity
  omega

end OMA.R_Erdos345_erdos_345_R1_H1_R2
