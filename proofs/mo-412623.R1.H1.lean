import OMAReductions.R_mo_412623_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of `OMA.R_mo_412623_R1.H1`: every positive orbit of `step` divides by its
decimal digit count infinitely often.

If an orbit never divided after step `T`, then `d_t` would strictly increase by
at most `K` while `d_t < 10^K`, forcing at least `(10^K - d_0) / K` steps before
reaching `X = 10^(5r)`. Each multiplication step requires a fresh prime power
`p_t^{a_t} <= d_t < X`. Comparing the count of primes in `(10^(4r), 10^(5r)]`
against Chebyshev's primorial bound `primorial X <= 4^X` using `4^3 = 64 < 100`
yields a contradiction for `r = d_0 + 10`.
-/

open OMA.S_mo_412623

namespace OMA.P_mo_412623_R1_H1

private lemma digits_length_pos {k : ℕ} (hk : 0 < k) :
    0 < (Nat.digits 10 k).length := by
  rw [Nat.lt_digits_length_iff (by norm_num : 1 < 10)]
  simpa using Nat.succ_le_of_lt hk

private lemma step_pos {k : ℕ} (hk : 0 < k) : 0 < step k := by
  unfold step
  dsimp only
  have hd : 0 < (Nat.digits 10 k).length := digits_length_pos hk
  split_ifs with hdiv
  · exact Nat.div_pos (Nat.le_of_dvd hk hdiv) hd
  · exact Nat.mul_pos hk hd

private lemma iterate_step_pos {n : ℕ} (hn : 0 < n) :
    ∀ t : ℕ, 0 < step^[t] n
  | 0 => hn
  | t + 1 => by
      rw [Function.iterate_succ_apply']
      exact step_pos (iterate_step_pos hn t)

private lemma poly_lt_ten_pow : ∀ r : ℕ, 10 ≤ r → 1 + 1200 * r ^ 2 < 10 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hstep : 1 + 1200 * (m + 1) ^ 2 ≤ 10 * (1 + 1200 * m ^ 2) := by
        nlinarith
      calc
        1 + 1200 * (m + 1) ^ 2 ≤ 10 * (1 + 1200 * m ^ 2) := hstep
        _ < 10 * 10 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 10 ^ (m + 1) := by rw [pow_succ']

private lemma final_contradiction {d0 r N Sbig Ssmall X Y : ℕ}
    (hr : r = d0 + 10)
    (hX : X = 10 ^ (5 * r))
    (hY : Y = 10 ^ (4 * r))
    (hsplit : Sbig + Ssmall = N)
    (hX_le : X ≤ d0 + N * (5 * r))
    (hsmall : Ssmall ≤ (Y + 1) * (20 * r))
    (hbig : 6 * r * Sbig ≤ X) : False := by
  have hr10 : 10 ≤ r := by omega
  have hpoly : 1 + 1200 * r ^ 2 < 10 ^ r := poly_lt_ten_pow r hr10
  have hY_pos : 1 ≤ Y := by
    rw [hY]
    exact Nat.one_le_pow (4 * r) 10 (by norm_num)
  have hXY : 10 ^ r * Y = X := by
    rw [hY, hX, ← pow_add]
    congr 1
    omega
  have hd0_le_Y : 6 * d0 ≤ Y := by
    have h6 : 6 * d0 ≤ 1 + 1200 * r ^ 2 := by nlinarith
    have h10r : 10 ^ r ≤ Y := by
      rw [hY]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (le_of_lt (lt_of_le_of_lt h6 hpoly)) h10r
  have hsmall_mul : 30 * r * Ssmall ≤ 600 * r ^ 2 * (Y + 1) := by
    calc
      30 * r * Ssmall ≤ 30 * r * ((Y + 1) * (20 * r)) :=
        Nat.mul_le_mul_left (30 * r) hsmall
      _ = 600 * r ^ 2 * (Y + 1) := by ring
  have h6X : 6 * X ≤ 6 * d0 + 5 * (6 * r * Sbig) + 30 * r * Ssmall := by
    have hN : X ≤ d0 + (Sbig + Ssmall) * (5 * r) := by rwa [hsplit]
    nlinarith
  have hX_ub : X ≤ 6 * d0 + 600 * r ^ 2 * (Y + 1) := by linarith
  have h1 : 6 * d0 + 600 * r ^ 2 * (Y + 1) ≤ (1 + 1200 * r ^ 2) * Y := by
    have : Y + 1 ≤ 2 * Y := by omega
    nlinarith
  have h2 : (1 + 1200 * r ^ 2) * Y < 10 ^ r * Y :=
    Nat.mul_lt_mul_of_pos_right hpoly (by omega)
  omega

end OMA.P_mo_412623_R1_H1

open OMA.P_mo_412623_R1_H1

theorem OMA.solution : OMA.R_mo_412623_R1.H1 := by
  intro n hn T
  by_contra hnot
  push Not at hnot
  let m : ℕ := step^[T] n
  let k : ℕ → ℕ := fun t => step^[t] m
  let d : ℕ → ℕ := fun t => (Nat.digits 10 (k t)).length
  have hm_pos : 0 < m := iterate_step_pos hn T
  have hk_pos : ∀ t, 0 < k t := iterate_step_pos hm_pos
  have hd_pos : ∀ t, 0 < d t := fun t => digits_length_pos (hk_pos t)
  have hd_ndiv : ∀ t, ¬ (d t ∣ k t) := by
    intro t
    have hshift : k t = step^[t + T] n :=
      (Function.iterate_add_apply step t T n).symm
    have h := hnot (t + T) (Nat.le_add_left T t)
    simpa [d, hshift] using h
  have hk_succ : ∀ t, k (t + 1) = k t * d t := by
    intro t
    change step^[t + 1] m = k t * d t
    rw [Function.iterate_succ_apply']
    change step (k t) = k t * d t
    unfold step
    dsimp only
    exact if_neg (hd_ndiv t)
  have hd_strictMono : ∀ t, d t < d (t + 1) := by
    intro t
    have hkle : k t ≤ k (t + 1) := by
      rw [hk_succ]
      exact Nat.le_mul_of_pos_right (k t) (hd_pos t)
    have hdle : d t ≤ d (t + 1) := Nat.le_length_digits_le 10 _ _ hkle
    have hdne : d t ≠ d (t + 1) := by
      intro heq
      have hdv : d (t + 1) ∣ k (t + 1) := by
        rw [hk_succ, ← heq]
        exact dvd_mul_left (d t) (k t)
      exact hd_ndiv (t + 1) hdv
    omega
  have hd_ge_id : ∀ t, t ≤ d t := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
        have hlt := hd_strictMono t
        omega
  have hk_dvd_of_le : ∀ {s t : ℕ}, s ≤ t → k s ∣ k t := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base => exact dvd_refl _
    | succ u _ ih =>
        rw [hk_succ u]
        exact dvd_mul_of_dvd_left ih (d u)
  have hd_step_le : ∀ {t K : ℕ}, d t < 10 ^ K → d (t + 1) ≤ d t + K := by
    intro t K hdt
    have hkt : k t < 10 ^ d t := Nat.lt_base_pow_length_digits (by norm_num : 1 < 10)
    have hmul : k (t + 1) < 10 ^ (d t + K) := by
      rw [hk_succ, pow_add]
      exact Nat.mul_lt_mul'' hkt hdt
    by_contra hgt
    push Not at hgt
    have hge : 10 ^ (d t + K) ≤ k (t + 1) :=
      (Nat.lt_digits_length_iff (by norm_num : 1 < 10) _).mp hgt
    omega
  let r : ℕ := d 0 + 10
  have hr10 : 10 ≤ r := Nat.le_add_left 10 (d 0)
  let X : ℕ := 10 ^ (5 * r)
  let Y : ℕ := 10 ^ (4 * r)
  have hexN : ∃ t, X ≤ d t := ⟨X, hd_ge_id X⟩
  let N : ℕ := Nat.find hexN
  have hN_ge : X ≤ d N := Nat.find_spec hexN
  have hN_lt : ∀ t < N, d t < X := fun t ht => Nat.lt_of_not_ge (Nat.find_min hexN ht)
  have hd_linear : ∀ t ≤ N, d t ≤ d 0 + t * (5 * r) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have htlt : t < N := Nat.lt_of_succ_le ht
        have h1 : d (t + 1) ≤ d t + 5 * r := hd_step_le (hN_lt t htlt)
        have h2 : d t ≤ d 0 + t * (5 * r) := ih (Nat.le_of_lt htlt)
        linarith
  have hX_le : X ≤ d 0 + N * (5 * r) := le_trans hN_ge (hd_linear N (le_refl N))
  have hexp : ∀ t, ∃ q, q.Prime ∧ (k t).factorization q < (d t).factorization q := by
    intro t
    have hiff := Nat.factorization_prime_le_iff_dvd (Nat.ne_of_gt (hd_pos t)) (Nat.ne_of_gt (hk_pos t))
    have hnotall : ¬ (∀ q : ℕ, q.Prime → (d t).factorization q ≤ (k t).factorization q) := by
      intro hall
      exact hd_ndiv t (hiff.mp hall)
    push Not at hnotall
    exact hnotall
  let p : ℕ → ℕ := fun t => Classical.choose (hexp t)
  let a : ℕ → ℕ := fun t => (d t).factorization (p t)
  have hp_prime : ∀ t, (p t).Prime := fun t => (Classical.choose_spec (hexp t)).1
  have hpa_lt : ∀ t, (k t).factorization (p t) < a t := fun t => (Classical.choose_spec (hexp t)).2
  have ha_pos : ∀ t, 1 ≤ a t := fun t => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hpa_lt t))
  have hpa_le : ∀ t, (p t) ^ (a t) ≤ d t := fun t =>
    Nat.le_of_dvd (hd_pos t) (Nat.ordProj_dvd (d t) (p t))
  have hpair_inj : Function.Injective (fun t => (p t, a t)) := by
    intro s t hst
    have hp_eq : p s = p t := congrArg Prod.fst hst
    have ha_eq : a s = a t := congrArg Prod.snd hst
    have hnot_lt : ∀ u v, u < v → p u = p v → a u = a v → False := by
      intro u v huv hpeq haeq
      have hdv : k (u + 1) ∣ k v := hk_dvd_of_le huv
      have hfle : (k (u + 1)).factorization (p u) ≤ (k v).factorization (p u) :=
        (Nat.factorization_prime_le_iff_dvd (Nat.ne_of_gt (hk_pos (u + 1))) (Nat.ne_of_gt (hk_pos v))).mpr hdv (p u) (hp_prime u)
      have hfmul : (k (u + 1)).factorization (p u) =
          (k u).factorization (p u) + (d u).factorization (p u) := by
        rw [hk_succ u, Nat.factorization_mul (Nat.ne_of_gt (hk_pos u)) (Nat.ne_of_gt (hd_pos u))]
        simp
      have hltv := hpa_lt v
      rw [← hpeq, ← haeq] at hltv
      change (k v).factorization (p u) < (d u).factorization (p u) at hltv
      omega
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact False.elim (hnot_lt s t hlt hp_eq ha_eq)
    · rfl
    · exact False.elim (hnot_lt t s hgt hp_eq.symm ha_eq.symm)
  let S_big : Finset ℕ := (Finset.range N).filter (fun t => Y < p t)
  let S_small : Finset ℕ := (Finset.range N).filter (fun t => ¬ (Y < p t))
  have hcard_split : S_big.card + S_small.card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun t => Y < p t)
    simpa [S_big, S_small] using h
  have hsmall_card : S_small.card ≤ (Y + 1) * (20 * r) := by
    let B : Finset (ℕ × ℕ) := Finset.range (Y + 1) ×ˢ Finset.range (20 * r)
    have hmaps : Set.MapsTo (fun t => (p t, a t)) (S_small : Set ℕ) (B : Set (ℕ × ℕ)) := by
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      have hple : p t ≤ Y := Nat.le_of_not_gt ht.2
      have h2pow : 2 ^ a t < 2 ^ (20 * r) := by
        have h2le : 2 ^ a t ≤ (p t) ^ a t :=
          Nat.pow_le_pow_left (hp_prime t).two_le (a t)
        have hltX : (p t) ^ a t < X := lt_of_le_of_lt (hpa_le t) (hN_lt t ht.1)
        have hXlt : X < 2 ^ (20 * r) := by
          change 10 ^ (5 * r) < 2 ^ (20 * r)
          have h10 : 10 ^ (5 * r) < 16 ^ (5 * r) :=
            Nat.pow_lt_pow_left (by norm_num) (by omega)
          have h16 : 16 ^ (5 * r) = 2 ^ (20 * r) := by
            have : (16 : ℕ) = 2 ^ 4 := by norm_num
            rw [this, ← pow_mul]
            ring_nf
          omega
        omega
      have halt : a t < 20 * r := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hple, halt⟩
    have hle := Finset.card_le_card_of_injOn (fun t => (p t, a t)) hmaps hpair_inj.injOn
    simpa [B, Finset.card_product] using hle
  have hbig_a_eq_one : ∀ t ∈ S_big, a t = 1 := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    have ha1 := ha_pos t
    by_contra hne
    have ha2 : 2 ≤ a t := by omega
    have hY2 : Y ^ 2 < (p t) ^ a t := by
      calc
        Y ^ 2 < (p t) ^ 2 := Nat.pow_lt_pow_left ht.2 (by norm_num)
        _ ≤ (p t) ^ a t := Nat.pow_le_pow_right (hp_prime t).pos ha2
    have hXY : X ≤ Y ^ 2 := by
      change 10 ^ (5 * r) ≤ (10 ^ (4 * r)) ^ 2
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hltX : (p t) ^ a t < X := lt_of_le_of_lt (hpa_le t) (hN_lt t ht.1)
    omega
  have hp_inj_big : Set.InjOn p (S_big : Set ℕ) := by
    intro s hs t ht hpst
    have has : a s = 1 := hbig_a_eq_one s hs
    have hat : a t = 1 := hbig_a_eq_one t ht
    exact hpair_inj (Prod.ext hpst (has.trans hat.symm))
  have hbig_bound : 6 * r * S_big.card ≤ X := by
    let P_big : Finset ℕ := S_big.image p
    have hPcard : P_big.card = S_big.card := Finset.card_image_of_injOn hp_inj_big
    have hPsub : P_big ⊆ Nat.primesLE X := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
      have htm : t < N := (Finset.mem_filter.mp ht).1 |> Finset.mem_range.mp
      have hqle : p t ≤ X := by
        have h1 : (p t) ^ 1 ≤ d t := by
          rw [← hbig_a_eq_one t ht]
          exact hpa_le t
        have h2 : d t < X := hN_lt t htm
        simpa using le_of_lt (lt_of_le_of_lt h1 h2)
      exact Nat.mem_primesLE.mpr ⟨hqle, hp_prime t⟩
    have hYpow : Y ^ S_big.card ≤ ∏ q ∈ P_big, q := by
      rw [← hPcard, ← Finset.prod_const]
      apply Finset.prod_le_prod'
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
      exact le_of_lt (Finset.mem_filter.mp ht).2
    have hprod_le : ∏ q ∈ P_big, q ≤ primorial X := by
      rw [primorial_eq_prod_primesLE]
      exact Finset.prod_le_prod_of_subset_of_one_le hPsub
        (fun _ _ => Nat.zero_le _)
        (fun q hq _ => (Nat.mem_primesLE.mp hq).2.one_le)
    have hYle4 : Y ^ S_big.card ≤ 4 ^ X :=
      le_trans (le_trans hYpow hprod_le) (primorial_le_four_pow X)
    have hcube : 10 ^ (12 * r * S_big.card) ≤ 10 ^ (2 * X) := by
      have h1 : (Y ^ S_big.card) ^ 3 ≤ (4 ^ X) ^ 3 := Nat.pow_le_pow_left hYle4 3
      have hL : (Y ^ S_big.card) ^ 3 = 10 ^ (12 * r * S_big.card) := by
        dsimp [Y]
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      have hR : (4 ^ X) ^ 3 ≤ 10 ^ (2 * X) := by
        calc
          (4 ^ X) ^ 3 = (4 ^ 3) ^ X := by rw [← pow_mul, mul_comm, pow_mul]
          _ = 64 ^ X := by norm_num
          _ ≤ 100 ^ X := Nat.pow_le_pow_left (by norm_num) X
          _ = (10 ^ 2) ^ X := by norm_num
          _ = 10 ^ (2 * X) := by rw [← pow_mul]
      rw [← hL]
      exact le_trans h1 hR
    have hexp_le : 12 * r * S_big.card ≤ 2 * X :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 10)).mp hcube
    linarith
  exact final_contradiction rfl rfl rfl hcard_split hX_le hsmall_card hbig_bound
