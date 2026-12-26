import OMAReductions.R_oeis_a273286_R1
open Bool renaming eq_false_iff → 𝒪,and_eq_true → 𝒶,false_eq_true → 𝓁
open Finset renaming mem_filter → 𝒥,range → 𝒩,mem_singleton → 𝒬,mem_sdiff → 𝒰,prod_union → 𝒱,Ioc → 𝒴,prod_le_prod' → 𝒷,mem_insert → 𝒹,mem_union → 𝒻,mem_Ioc → 𝒽,disjoint_left → 𝒿,mem_inter → 𝓀,prod_mul_distrib → 𝓅,card_insert_of_notMem → 𝓈,range_add_one → 𝓋,filter_insert → 𝓌,card_le_card → 𝓏,eq_empty_iff_forall_notMem → 𝓑,mem_range → 𝓓,card_union_of_disjoint → 𝓔,prod_pos → 𝓖,disjoint_sdiff → 𝓢,filter_subset → 𝓥,notMem_empty → 𝓨,prod_insert → 𝓩,card_le_two → 𝓪,sum_union → 𝓭,sum_empty → 𝓮,prod_pow → 𝓱,Icc → 𝓹,sum_singleton → 𝓻,sum_range_succ → 𝓼,sum_map → 𝓽,sum_le_sum → 𝓾,sum_filter → 𝓿,sum_congr → 𝔀,sum_bij → 𝔁,sum_add_distrib → 𝔂,mem_image → 𝔃,mem_Icc → 𝔄,filter_union → 𝔅,filter_image → 𝔇,card_image_of_injective → 𝔈
open List renaming mem_cons → 𝓊,mem_cons_of_mem → 𝓎,mem_cons_self → 𝓒,nodup_cons → 𝔉
open Nat renaming primeCounting → 𝒜,monotone_primeCounting → 𝒞,mul_le_mul_left → 𝒢,pow_le_pow_left → 𝒦,prime_of_mem_primeFactors → 𝒯,mul_le_mul → 𝒲,le_of_mul_le_mul_right → 𝒳,mul_le_mul_right → 𝒵,pow_pos → 𝒸,beq_eq → 𝒾,pow_le_pow_right → 𝓂,mul_div_cancel' → 𝓃,pos_of_mem_divisors → 𝓆,dvd_of_mem_divisors → 𝓇,ble_eq → 𝓉,add_le_add_right → 𝓐,mem_divisors → 𝓗,le_induction → 𝓘,mul_pos → 𝓙,dvd_of_mem_primeFactors → 𝓚,blt_eq → 𝓛,mul_lt_mul_of_pos_left → 𝓜,dvd_prime → 𝓠,strong_induction_on → 𝓣,mod_eq_zero_of_dvd → 𝓦,dvd_of_mod_eq_zero → 𝓧,not_dvd_ordCompl → 𝓫,pow_log_le_self → 𝓬,primeCounting' → 𝓯,div_dvd_of_dvd → 𝓰,add_sub_of_le → 𝓲,minFac_prime → 𝓶,minFac_dvd → 𝓷,le_of_dvd → 𝓸,Coprime → 𝓺
open Nat.Prime renaming factorization_pos_of_dvd → 𝓍


/-!
证明 OEIS A273286 归约步骤 `oeis-a273286.R1.H2`（分解唯一性）：
对任意正整数 `n` 及两组满足 `D n p q` 与 `D n p' q'` 的素数对，若 `p < p' ≤ q' < q`，
则由 `(π(p') - π(p)) * π(q') = π(p) * (π(q) - π(q'))` 结合模 6 素数间距界、
纯自然数 Chebyshev 下界与素数阶乘除数和上界，对 `n ≥ 2^30` 导出渐近矛盾，
对 `3000 ≤ n < 2^30` 经由两步 `q' = n - p'` 自举与小范围素数间隙界导出矛盾，
对 `n < 3000` 通过经证明等价的快速筛树有限检验排除。
-/

-- Step oeis-a273286.R1.H2: hypothesis H2 of reduction oeis-a273286.R1
-- Credit: @zlutao663939-hub

namespace OMA.P_oeis_a273286_R1_H2

open OMA.S_oeis_a273286 Finset

/-! ### 第一部分：`Nat.primeCounting` 与模 6 区间上界 -/

private lemma primeCounting_eq_card_filter (x : ℕ) :
    𝒜                 x = ((𝒩            (x + 1)).filter Nat.Prime).card := by
  rw [𝒜                , 𝓯                 , Nat.count_eq_card_filter_range]

private lemma primeCounting_succ (x : ℕ) :
    𝒜                 (x + 1) = 𝒜                 x + if (x + 1).Prime then 1 else 0 := by
  unfold 𝒜                 𝓯                 
  rw [Nat.count_succ]

private lemma primeCounting_lt_of_lt_prime {p p' : ℕ} (hp' : p'.Prime) (hlt : p < p') :
    𝒜                 p < 𝒜                 p' := by
  have h1 : 𝒜                 p ≤ 𝒜                 (p' - 1) :=
    𝒞                          (by omega)
  have h2 : 𝒜                 p' = 𝒜                 (p' - 1) + 1 := by
    have heq : p' = (p' - 1) + 1 := by omega
    conv_lhs => rw [heq]
    rw [primeCounting_succ, ← heq, if_pos hp']
  omega

private lemma primeCounting_sub_eq_card_Ioc {a b : ℕ} (hab : a ≤ b) :
    𝒜                 b - 𝒜                 a = ((𝒴          a b).filter Nat.Prime).card := by
  rw [primeCounting_eq_card_filter, primeCounting_eq_card_filter]
  have hunion : (𝒩            (b + 1)).filter Nat.Prime =
      (𝒩            (a + 1)).filter Nat.Prime ∪ (𝒴          a b).filter Nat.Prime := by
    ext x
    simp only [𝒥                , 𝒻               , 𝓓               , 𝒽             ]
    constructor
    · rintro ⟨hx, hp⟩
      by_cases hxa : x < a + 1
      · exact Or.inl ⟨hxa, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨hx, hp⟩ | ⟨⟨_, hx⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
  have hdisj : Disjoint ((𝒩            (a + 1)).filter Nat.Prime)
      ((𝒴          a b).filter Nat.Prime) := by
    rw [𝒿                   ]
    intro x h1 h2
    have := (𝓓.mp                (𝒥.mp                 h1).1)
    have := (𝒽.mp              (𝒥.mp                 h2).1).1
    omega
  rw [hunion, 𝓔                             hdisj, Nat.add_sub_cancel_left]

private lemma mod6_block_card (a : ℕ) :
    ((𝒴          a (a + 6)).filter fun x => x % 6 = 1 ∨ x % 6 = 5).card = 2 := by
  have hset : 𝒴          a (a + 6) = {a + 1, a + 2, a + 3, a + 4, a + 5, a + 6} := by
    ext x
    simp only [𝒽             , 𝒹                , 𝒬                   ]
    omega
  rw [hset]
  have hr : a % 6 < 6 := Nat.mod_lt a (by decide)
  set r := a % 6
  have hm : ∀ k : ℕ, (a + k) % 6 = (r + k) % 6 := fun k => by
    dsimp [r]; omega
  have hcard : ∀ s : Finset ℕ, s = {a + 1, a + 2, a + 3, a + 4, a + 5, a + 6} →
      (s.filter fun x => x % 6 = 1 ∨ x % 6 = 5).card =
      ((𝓹          1 6).filter fun k => (r + k) % 6 = 1 ∨ (r + k) % 6 = 5).card := by
    intro s hs
    rw [hs]
    have himg : ({a + 1, a + 2, a + 3, a + 4, a + 5, a + 6} : Finset ℕ) =
        (𝓹          1 6).image (fun k => a + k) := by
      ext x
      simp only [𝒹                , 𝒬                   , 𝔃               , 𝔄             ]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
        · exact ⟨5, by omega, rfl⟩
        · exact ⟨6, by omega, rfl⟩
      · rintro ⟨k, ⟨hk1, hk6⟩, rfl⟩
        omega
    rw [himg, 𝔇                  , 𝔈                              _ (fun _ _ h => by omega)]
    congr 1
    ext k
    simp only [𝒥                , hm]
  rw [hcard _ rfl]
  interval_cases r <;> decide

private lemma mod6_even_bound (a : ℕ) :
    ∀ k : ℕ, 3 * ((𝒴          a (a + 2 * k)).filter fun x => x % 6 = 1 ∨ x % 6 = 5).card ≤
      2 * k + 2 := by
  intro k
  induction k using 𝓣                       with
  | h k ih =>
    by_cases hk : k < 3
    · have hle : ((𝒴          a (a + 2 * k)).filter fun x => x % 6 = 1 ∨ x % 6 = 5).card ≤
          ((𝒴          a (a + 2 * k)).filter fun x => x % 2 = 1).card := by
        apply 𝓏                  
        intro x hx
        have h1 := 𝒥.mp                 hx
        refine 𝒥.mpr                 ⟨h1.1, ?_⟩
        omega
      have hodd : ((𝒴          a (a + 2 * k)).filter fun x => x % 2 = 1).card ≤ k := by
        interval_cases k
        · simp
        · have hset : 𝒴          a (a + 2) = {a + 1, a + 2} := by
            ext x; simp only [𝒽             , 𝒹                , 𝒬                   ]; omega
          rw [hset]
          by_cases ha : a % 2 = 0
          · have : ({a + 1, a + 2} : Finset ℕ).filter (fun x => x % 2 = 1) = {a + 1} := by
              ext x; simp only [𝒥                , 𝒹                , 𝒬                   ]; omega
            rw [this]; simp
          · have : ({a + 1, a + 2} : Finset ℕ).filter (fun x => x % 2 = 1) = {a + 2} := by
              ext x; simp only [𝒥                , 𝒹                , 𝒬                   ]; omega
            rw [this]; simp
        · have hset : 𝒴          a (a + 4) = {a + 1, a + 2, a + 3, a + 4} := by
            ext x; simp only [𝒽             , 𝒹                , 𝒬                   ]; omega
          rw [hset]
          by_cases ha : a % 2 = 0
          · have : ({a + 1, a + 2, a + 3, a + 4} : Finset ℕ).filter (fun x => x % 2 = 1) =
                {a + 1, a + 3} := by
              ext x; simp only [𝒥                , 𝒹                , 𝒬                   ]; omega
            rw [this]
            exact 𝓪                 
          · have : ({a + 1, a + 2, a + 3, a + 4} : Finset ℕ).filter (fun x => x % 2 = 1) =
                {a + 2, a + 4} := by
              ext x; simp only [𝒥                , 𝒹                , 𝒬                   ]; omega
            rw [this]
            exact 𝓪                 
      omega
    · have hk3 : 3 ≤ k := by omega
      have hsplit : 𝒴          a (a + 2 * k) =
          𝒴          a (a + 2 * (k - 3)) ∪ 𝒴          (a + 2 * (k - 3)) (a + 2 * (k - 3) + 6) := by
        ext x
        simp only [𝒽             , 𝒻               ]
        omega
      have hdisj : Disjoint (𝒴          a (a + 2 * (k - 3)))
          (𝒴          (a + 2 * (k - 3)) (a + 2 * (k - 3) + 6)) := by
        rw [𝒿                   ]
        intro x h1 h2
        have := (𝒽.mp              h1).2
        have := (𝒽.mp              h2).1
        omega
      rw [hsplit, 𝔅                  ,
        𝓔                             (hdisj.mono (𝓥                    _ _) (𝓥                    _ _)),
        mod6_block_card]
      have hprev := ih (k - 3) (by omega)
      omega

private lemma three_mul_primeCounting_sub_le {q' q : ℕ} (hq' : 5 ≤ q') (hle : q' ≤ q)
    (heven : Even (q - q')) :
    3 * (𝒜                 q - 𝒜                 q') ≤ (q - q') + 2 := by
  obtain ⟨k, hk⟩ := heven
  have hq : q = q' + 2 * k := by omega
  rw [primeCounting_sub_eq_card_Ioc hle, hq]
  have hsub : (𝒴          q' (q' + 2 * k)).filter Nat.Prime ⊆
      (𝒴          q' (q' + 2 * k)).filter fun x => x % 6 = 1 ∨ x % 6 = 5 := by
    intro x hx
    have h1 := 𝒥.mp                 hx
    have h2 := 𝒽.mp              h1.1
    refine 𝒥.mpr                 ⟨h1.1, ?_⟩
    have hp : x.Prime := h1.2
    have h2nd : ¬ 2 ∣ x := fun hd => by
      have := (𝓠             hp).mp hd
      omega
    have h3nd : ¬ 3 ∣ x := fun hd => by
      have := (𝓠             hp).mp hd
      omega
    omega
  have hle_card := 𝓏                   hsub
  have hmb := mod6_even_bound q' k
  omega

/-! ### 第二部分：纯自然数 Chebyshev 素数计数下界 -/

private lemma chebyshev_pow (m : ℕ) (hm : 1 ≤ m) :
    4 ^ m ≤ (2 * m + 1) * (2 * m) ^ (𝒜                 (2 * m)) := by
  have h1 : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
    have hsum : ∑ k ∈ 𝒩            (2 * m + 1), (2 * m).choose k = 2 ^ (2 * m) :=
      Nat.sum_range_choose (2 * m)
    have hpow : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [hpow, ← hsum]
    calc
      ∑ k ∈ 𝒩            (2 * m + 1), (2 * m).choose k
          ≤ ∑ _k ∈ 𝒩            (2 * m + 1), (2 * m).choose m :=
            𝓾                 fun k _ => by simpa using Nat.choose_le_middle k (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have h2 : (2 * m).choose m ≤ (2 * m) ^ (𝒜                 (2 * m)) := by
    have hfac := Nat.prod_factorization_pow_eq_self hpos.ne'
    have hsub : ((2 * m).choose m).primeFactors ⊆ (𝒩            (2 * m + 1)).filter Nat.Prime := by
      intro p hp
      have hp' := 𝒯                             hp
      have hdvd := 𝓚                           hp
      refine 𝒥.mpr                 ⟨𝓓.mpr                ?_, hp'⟩
      by_contra hbig
      have hlt : 2 * m < p := by omega
      have hzero : ((2 * m).choose m).factorization p = 0 :=
        Nat.factorization_choose_eq_zero_of_lt hlt
      have hpos_f : 0 < ((2 * m).choose m).factorization p :=
        𝓍                                  hp' hpos.ne' hdvd
      omega
    have hprod_le : ((2 * m).choose m).factorization.prod (fun p e => p ^ e) ≤
        (2 * m) ^ ((2 * m).choose m).primeFactors.card := by
      rw [Finsupp.prod, Nat.support_factorization]
      calc
        ∏ p ∈ ((2 * m).choose m).primeFactors, p ^ ((2 * m).choose m).factorization p
            ≤ ∏ _p ∈ ((2 * m).choose m).primeFactors, (2 * m) := by
              apply 𝒷                   
              intro p hp
              have hp' := 𝒯                             hp
              calc
                p ^ ((2 * m).choose m).factorization p
                    ≤ p ^ Nat.log p (2 * m) :=
                      𝓂                    hp'.pos Nat.factorization_choose_le_log
                _ ≤ 2 * m := 𝓬                   p (by omega)
        _ = (2 * m) ^ ((2 * m).choose m).primeFactors.card := by simp
    calc
      (2 * m).choose m = ((2 * m).choose m).factorization.prod (fun p e => p ^ e) := hfac.symm
      _ ≤ (2 * m) ^ ((2 * m).choose m).primeFactors.card := hprod_le
      _ ≤ (2 * m) ^ (𝒜                 (2 * m)) := by
            rw [primeCounting_eq_card_filter]
            exact 𝓂                    (by omega) (𝓏                   hsub)
  exact le_trans h1 (𝒢                   _ h2)

private lemma chebyshev_nat {x L : ℕ} (hx : 2 ≤ x) (hL : 2 * (x / 2) + 1 ≤ 2 ^ L) :
    2 * (x / 2) ≤ L * (𝒜                 x + 1) := by
  let m := x / 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hpi : 𝒜                 (2 * m) ≤ 𝒜                 x :=
    𝒞                          (by dsimp [m]; omega)
  have hpow : 2 ^ (2 * m) ≤ 2 ^ (L * (𝒜                 x + 1)) := by
    calc
      2 ^ (2 * m) = 4 ^ m := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      _ ≤ (2 * m + 1) * (2 * m) ^ (𝒜                 (2 * m)) := chebyshev_pow m hm
      _ ≤ (2 * m + 1) * (2 * m) ^ (𝒜                 x) :=
            𝒢                   _ (𝓂                    (by omega) hpi)
      _ ≤ 2 ^ L * (2 ^ L) ^ (𝒜                 x) :=
            𝒲              hL (𝒦                   (by omega) _)
      _ = 2 ^ (L * (𝒜                 x + 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1; ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-! ### 第三部分：纯自然数除数和 `σ(n)` 上界（通用界与素数阶乘界） -/

private lemma sum_divisors_prime_pow_mul {p a : ℕ} (hp : p.Prime) :
    (∑ d ∈ (p ^ a).divisors, d) * (p - 1) ≤ p ^ a * p := by
  rw [Nat.divisors_prime_pow hp, 𝓽             ]
  simp only [Function.Embedding.coeFn_mk]
  have hgeom : (∑ i ∈ 𝒩            (a + 1), p ^ i) * (p - 1) + 1 = p ^ (a + 1) := by
    induction a with
    | zero =>
      have : 2 ≤ p := hp.two_le
      simp; omega
    | succ a ih =>
      rw [𝓼                    , Nat.add_mul, Nat.add_right_comm, ih, pow_succ]
      have hp1 : 1 ≤ p := hp.one_le
      zify [hp1]
      ring
  rw [pow_succ] at hgeom
  omega

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (h : 𝓺           a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma sigma_mul_prod_pred_le : ∀ n : ℕ, 1 ≤ n →
    (∑ d ∈ n.divisors, d) * (∏ p ∈ n.primeFactors, (p - 1)) ≤
      n * (∏ p ∈ n.primeFactors, p) := by
  intro n
  induction n using 𝓣                       with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    · let p := n.minFac
      have hp : p.Prime := 𝓶                hn1
      let a := n.factorization p
      have ha : 1 ≤ a := 𝓍                                  hp (by omega) (𝓷              n)
      have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ a
      have hn_eq : n = p ^ a * m := (𝓃                   hpa_dvd).symm
      have hm_pos : 1 ≤ m := Nat.div_pos (𝓸             (by omega) hpa_dvd) (𝒸           hp.pos)
      have hcop : 𝓺           (p ^ a) m := by
        have hnd : ¬ p ∣ m := 𝓫                    hp (by omega)
        exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left a
      have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := by
        rw [hn_eq]
        exact lt_mul_of_one_lt_left hm_pos hpa_gt1
      have hih := ih m hm_lt hm_pos
      have hdiv_sum : ∑ d ∈ n.divisors, d =
          (∑ d ∈ (p ^ a).divisors, d) * (∑ d ∈ m.divisors, d) := by
        rw [hn_eq]
        exact sum_divisors_mul_of_coprime hcop
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) (by omega),
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        ext q; simp
      have hp_not_mem : p ∉ m.primeFactors := by
        intro hmem
        exact 𝓫                    hp (by omega) (𝓚                           hmem)
      rw [hdiv_sum, hpf_eq, 𝓩                  hp_not_mem, 𝓩                  hp_not_mem, hn_eq]
      have hp_ineq := sum_divisors_prime_pow_mul (a := a) hp
      calc
        (∑ d ∈ (p ^ a).divisors, d) * (∑ d ∈ m.divisors, d) * ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1))
            = ((∑ d ∈ (p ^ a).divisors, d) * (p - 1)) *
                ((∑ d ∈ m.divisors, d) * ∏ q ∈ m.primeFactors, (q - 1)) := by ring
        _ ≤ (p ^ a * p) * (m * ∏ q ∈ m.primeFactors, q) := 𝒲              hp_ineq hih
        _ = p ^ a * m * (p * ∏ q ∈ m.primeFactors, q) := by ring

private lemma prod_primeFactors_le (n : ℕ) (hn : 1 ≤ n) :
    ∏ p ∈ n.primeFactors, p ≤ n := by
  exact 𝓸             hn (Nat.prod_primeFactors_dvd n)

private lemma sigma_primorial_le (P : Finset ℕ) (B : ℕ) (hB : 2 ≤ B)
    (hP_prime : ∀ p ∈ P, p.Prime) (hP_lt : ∀ p ∈ P, p < B)
    (hP_all : ∀ p, p.Prime → p < B → p ∈ P)
    (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n < (∏ p ∈ P, p) * B) :
    (∑ d ∈ n.divisors, d) * (∏ p ∈ P, (p - 1)) ≤ n * (∏ p ∈ P, p) := by
  let S := n.primeFactors
  let Sin := S ∩ P
  let Sout := S \ P
  let Pout := P \ Sin
  have hS_split : S = Sin ∪ Sout := by
    ext x; simp only [Sin, Sout, 𝒻               , 𝓀               , 𝒰               ]; tauto
  have hS_disj : Disjoint Sin Sout :=
    𝒿.mpr                    fun _ h1 h2 => (𝒰.mp                h2).2 (𝓀.mp                h1).2
  have hP_split : P = Sin ∪ Pout := by
    ext x; simp only [Sin, Pout, 𝒻               , 𝓀               , 𝒰               ]; tauto
  have hP_disj : Disjoint Sin Pout := 𝓢                    
  have hSout_ge : ∀ q ∈ Sout, B ≤ q := by
    intro q hq
    have hqS : q ∈ S := (𝒰.mp                hq).1
    have hqP : q ∉ P := (𝒰.mp                hq).2
    have hqp : q.Prime := 𝒯                             hqS
    by_contra hlt
    exact hqP (hP_all q hqp (by omega))
  have hPout_lt : ∀ p ∈ Pout, p < B := fun p hp => hP_lt p (𝒰.mp                hp).1
  have hcard_le : Sout.card ≤ Pout.card := by
    by_contra hbig
    have hge : Pout.card + 1 ≤ Sout.card := by omega
    have hprod_Sout : B ^ Sout.card ≤ ∏ q ∈ Sout, q := by
      calc
        B ^ Sout.card = ∏ _q ∈ Sout, B := by simp
        _ ≤ ∏ q ∈ Sout, q := 𝒷                    fun q hq => hSout_ge q hq
    have hprod_Pout : ∏ p ∈ Pout, p ≤ B ^ Pout.card := by
      calc
        ∏ p ∈ Pout, p ≤ ∏ _p ∈ Pout, B := 𝒷                    fun p hp => le_of_lt (hPout_lt p hp)
        _ = B ^ Pout.card := by simp
    have hpow_le : B ^ Pout.card * B ≤ B ^ Sout.card := by
      rw [← pow_succ]
      exact 𝓂                    (by omega) hge
    have hbig_n : (∏ p ∈ P, p) * B ≤ n := by
      calc
        (∏ p ∈ P, p) * B = (∏ p ∈ Sin, p) * (∏ p ∈ Pout, p) * B := by
            rw [hP_split, 𝒱                 hP_disj]
        _ = (∏ p ∈ Sin, p) * ((∏ p ∈ Pout, p) * B) := by ring
        _ ≤ (∏ p ∈ Sin, p) * (B ^ Pout.card * B) :=
            𝒢                   _ (𝒵                    B hprod_Pout)
        _ ≤ (∏ p ∈ Sin, p) * B ^ Sout.card := 𝒢                   _ hpow_le
        _ ≤ (∏ p ∈ Sin, p) * (∏ q ∈ Sout, q) := 𝒢                   _ hprod_Sout
        _ = ∏ q ∈ S, q := by rw [hS_split, 𝒱                 hS_disj]
        _ ≤ n := prod_primeFactors_le n hn1
    omega
  have hratio_Sout : (∏ q ∈ Sout, q) * (B - 1) ^ Sout.card ≤
      B ^ Sout.card * (∏ q ∈ Sout, (q - 1)) := by
    calc
      (∏ q ∈ Sout, q) * (B - 1) ^ Sout.card
          = ∏ q ∈ Sout, (q * (B - 1)) := by rw [𝓅                      ]; simp
      _ ≤ ∏ q ∈ Sout, (B * (q - 1)) := by
            apply 𝒷                   
            intro q hq
            have hqB := hSout_ge q hq
            zify [show 1 ≤ B by omega, show 1 ≤ q by omega]
            nlinarith
      _ = B ^ Sout.card * (∏ q ∈ Sout, (q - 1)) := by rw [𝓅                      ]; simp
  have hratio_Pout : B ^ Pout.card * (∏ p ∈ Pout, (p - 1)) ≤
      (B - 1) ^ Pout.card * (∏ p ∈ Pout, p) := by
    calc
      B ^ Pout.card * (∏ p ∈ Pout, (p - 1))
          = ∏ p ∈ Pout, (B * (p - 1)) := by rw [𝓅                      ]; simp
      _ ≤ ∏ p ∈ Pout, ((B - 1) * p) := by
            apply 𝒷                   
            intro p hp
            have hpB := hPout_lt p hp
            have hp2 : 2 ≤ p := (hP_prime p (𝒰.mp                hp).1).two_le
            zify [show 1 ≤ B by omega, show 1 ≤ p by omega]
            nlinarith
      _ = (B - 1) ^ Pout.card * (∏ p ∈ Pout, p) := by rw [𝓅                      ]; simp
  have hdiff_pow : (B - 1) ^ (Pout.card - Sout.card) ≤ B ^ (Pout.card - Sout.card) :=
    𝒦                   (by omega) _
  have hcore : (∏ q ∈ Sout, q) * (∏ p ∈ Pout, (p - 1)) ≤
      (∏ p ∈ Pout, p) * (∏ q ∈ Sout, (q - 1)) := by
    have hpos : 0 < (B - 1) ^ Sout.card * B ^ Pout.card := by
      exact 𝓙           (𝒸           (by omega)) (𝒸           (by omega))
    have hmul : (∏ q ∈ Sout, q) * (∏ p ∈ Pout, (p - 1)) * ((B - 1) ^ Sout.card * B ^ Pout.card) ≤
        (∏ p ∈ Pout, p) * (∏ q ∈ Sout, (q - 1)) * ((B - 1) ^ Sout.card * B ^ Pout.card) := by
      have hBsplit : B ^ Pout.card = B ^ Sout.card * B ^ (Pout.card - Sout.card) := by
        rw [← pow_add, 𝓲                 hcard_le]
      have hB1split : (B - 1) ^ Pout.card = (B - 1) ^ Sout.card * (B - 1) ^ (Pout.card - Sout.card) := by
        rw [← pow_add, 𝓲                 hcard_le]
      calc
        (∏ q ∈ Sout, q) * (∏ p ∈ Pout, (p - 1)) * ((B - 1) ^ Sout.card * B ^ Pout.card)
            = ((∏ q ∈ Sout, q) * (B - 1) ^ Sout.card) * (B ^ Pout.card * (∏ p ∈ Pout, (p - 1))) := by
                ring
        _ ≤ (B ^ Sout.card * (∏ q ∈ Sout, (q - 1))) * ((B - 1) ^ Pout.card * (∏ p ∈ Pout, p)) :=
              𝒲              hratio_Sout hratio_Pout
        _ = (∏ p ∈ Pout, p) * (∏ q ∈ Sout, (q - 1)) *
              ((B - 1) ^ Sout.card * (B ^ Sout.card * (B - 1) ^ (Pout.card - Sout.card))) := by
              rw [hB1split]; ring
        _ ≤ (∏ p ∈ Pout, p) * (∏ q ∈ Sout, (q - 1)) *
              ((B - 1) ^ Sout.card * (B ^ Sout.card * B ^ (Pout.card - Sout.card))) :=
              𝒢                   _ (𝒢                   _ (𝒢                   _ hdiff_pow))
        _ = (∏ p ∈ Pout, p) * (∏ q ∈ Sout, (q - 1)) * ((B - 1) ^ Sout.card * B ^ Pout.card) := by
              rw [← hBsplit]
    exact 𝒳                          hmul hpos
  have hS_prod : (∏ q ∈ S, q) * (∏ p ∈ P, (p - 1)) ≤ (∏ p ∈ P, p) * (∏ q ∈ S, (q - 1)) := by
    rw [hS_split, hP_split, 𝒱                 hS_disj, 𝒱                 hS_disj,
      𝒱                 hP_disj, 𝒱                 hP_disj]
    calc
      (∏ p ∈ Sin, p) * (∏ q ∈ Sout, q) * ((∏ p ∈ Sin, (p - 1)) * (∏ p ∈ Pout, (p - 1)))
          = ((∏ p ∈ Sin, p) * (∏ p ∈ Sin, (p - 1))) * ((∏ q ∈ Sout, q) * (∏ p ∈ Pout, (p - 1))) := by
              ring
      _ ≤ ((∏ p ∈ Sin, p) * (∏ p ∈ Sin, (p - 1))) * ((∏ p ∈ Pout, p) * (∏ q ∈ Sout, (q - 1))) :=
            𝒢                   _ hcore
      _ = (∏ p ∈ Sin, p) * (∏ p ∈ Pout, p) * ((∏ p ∈ Sin, (p - 1)) * (∏ q ∈ Sout, (q - 1))) := by
            ring
  have hSpred_pos : 0 < ∏ q ∈ S, (q - 1) := by
    apply 𝓖              
    intro q hq
    have := (𝒯                             hq).two_le
    omega
  have hmul_all : (∑ d ∈ n.divisors, d) * (∏ p ∈ P, (p - 1)) * (∏ q ∈ S, (q - 1)) ≤
      n * (∏ p ∈ P, p) * (∏ q ∈ S, (q - 1)) := by
    calc
      (∑ d ∈ n.divisors, d) * (∏ p ∈ P, (p - 1)) * (∏ q ∈ S, (q - 1))
          = ((∑ d ∈ n.divisors, d) * (∏ q ∈ S, (q - 1))) * (∏ p ∈ P, (p - 1)) := by ring
      _ ≤ (n * (∏ q ∈ S, q)) * (∏ p ∈ P, (p - 1)) :=
            𝒵                    _ (sigma_mul_prod_pred_le n hn1)
      _ = n * ((∏ q ∈ S, q) * (∏ p ∈ P, (p - 1))) := by ring
      _ ≤ n * ((∏ p ∈ P, p) * (∏ q ∈ S, (q - 1))) := 𝒢                   n hS_prod
      _ = n * (∏ p ∈ P, p) * (∏ q ∈ S, (q - 1)) := by ring
  exact 𝒳                          hmul_all hSpred_pos

private lemma sigma_le_30030 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 30030) :
    16 * (∑ d ∈ n.divisors, d) ≤ 77 * n := by
  have hall : ∀ p : Fin 13, p.val.Prime → p.val ∈ ({2, 3, 5, 7, 11} : Finset ℕ) := by decide
  have h := sigma_primorial_le ({2, 3, 5, 7, 11} : Finset ℕ) 13 (by decide)
    (by decide) (by decide) (fun p hp hlt => hall ⟨p, hlt⟩ hp)
    n hn1 (by simpa using hn2)
  have h1 : ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (p - 1) = 480 := by decide
  have h2 : ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p = 2310 := by decide
  rw [h1, h2] at h
  omega

private lemma sigma_le_510510 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 510510) :
    192 * (∑ d ∈ n.divisors, d) ≤ 1001 * n := by
  have hall : ∀ p : Fin 17, p.val.Prime → p.val ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
  have h := sigma_primorial_le ({2, 3, 5, 7, 11, 13} : Finset ℕ) 17 (by decide)
    (by decide) (by decide) (fun p hp hlt => hall ⟨p, hlt⟩ hp)
    n hn1 (by simpa using hn2)
  have h1 : ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (p - 1) = 5760 := by decide
  have h2 : ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), p = 30030 := by decide
  rw [h1, h2] at h
  omega

private lemma sigma_le_2pow30 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < 2 ^ 30) :
    100 * (∑ d ∈ n.divisors, d) ≤ 612 * n := by
  have hall : ∀ p : Fin 29, p.val.Prime → p.val ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
    decide
  have h := sigma_primorial_le ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) 29 (by decide)
    (by decide) (by decide) (fun p hp hlt => hall ⟨p, hlt⟩ hp)
    n hn1 (by
      have hval : (∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), p) * 29 = 6469693230 := by
        decide
      omega)
  have h1 : ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (p - 1) = 36495360 := by decide
  have h2 : ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), p = 223092870 := by decide
  rw [h1, h2] at h
  omega

private lemma pow44_le_pred_pow45 : ∀ p : ℕ, 17 ≤ p → p ^ 44 ≤ (p - 1) ^ 45 := by
  intro p hp
  induction p, hp using 𝓘                with
  | base => decide
  | succ k hk ih =>
    have hsq : (k + 1) * (k - 1) ≤ k * k := by
      zify [show 1 ≤ k by omega]
      nlinarith
    have hpow : ((k + 1) * (k - 1)) ^ 44 ≤ (k * k) ^ 44 := 𝒦                   hsq 44
    rw [mul_pow, mul_pow] at hpow
    have hstep : (k + 1) ^ 44 * (k - 1) ^ 44 ≤ (k - 1) ^ 45 * k ^ 44 := by
      calc
        (k + 1) ^ 44 * (k - 1) ^ 44 ≤ k ^ 44 * k ^ 44 := hpow
        _ ≤ (k - 1) ^ 45 * k ^ 44 := 𝒵                    _ ih
    have h1 : (k - 1) ^ 45 = (k - 1) ^ 44 * (k - 1) := by rw [pow_succ]
    rw [h1] at hstep
    have hpos : 0 < (k - 1) ^ 44 := 𝒸           (by omega)
    have hle : (k + 1) ^ 44 ≤ (k - 1) * k ^ 44 :=
      𝒳                          (by linarith) hpos
    have hlt : (k - 1) * k ^ 44 ≤ k * k ^ 44 := 𝒵                    _ (by omega)
    simpa [pow_succ'] using le_trans hle hlt

private lemma sigma_pow45_le {n : ℕ} (hn : 1 ≤ n) :
    192 ^ 45 * (∑ d ∈ n.divisors, d) ^ 45 ≤ 1001 ^ 45 * n ^ 46 := by
  let P6 : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let S := n.primeFactors
  let S1 := S ∩ P6
  let S2 := S \ P6
  have hsplit : S = S1 ∪ S2 := by
    ext x; simp only [S1, S2, 𝒻               , 𝓀               , 𝒰               ]; tauto
  have hdisj : Disjoint S1 S2 :=
    𝒿.mpr                    fun _ h1 h2 => (𝒰.mp                h2).2 (𝓀.mp                h1).2
  have h1 : 192 * (∏ p ∈ S1, p) ≤ 1001 * (∏ p ∈ S1, (p - 1)) := by
    have hPsub : P6 = S1 ∪ (P6 \ S1) := by
      ext x; simp only [S1, 𝒻               , 𝓀               , 𝒰               ]; tauto
    have hPdisj : Disjoint S1 (P6 \ S1) := 𝓢                    
    have hle_rest : ∏ p ∈ P6 \ S1, (p - 1) ≤ ∏ p ∈ P6 \ S1, p :=
      𝒷                    fun p _ => by omega
    have h5760 : ∏ p ∈ P6, (p - 1) = 5760 := by decide
    have h30030 : ∏ p ∈ P6, p = 30030 := by decide
    have hmul : (∏ p ∈ S1, p) * 5760 ≤ 30030 * (∏ p ∈ S1, (p - 1)) := by
      rw [← h5760, ← h30030, hPsub, 𝒱                 hPdisj, 𝒱                 hPdisj]
      calc
        (∏ p ∈ S1, p) * ((∏ p ∈ S1, (p - 1)) * (∏ p ∈ P6 \ S1, (p - 1)))
            = ((∏ p ∈ S1, p) * (∏ p ∈ S1, (p - 1))) * (∏ p ∈ P6 \ S1, (p - 1)) := by ring
        _ ≤ ((∏ p ∈ S1, p) * (∏ p ∈ S1, (p - 1))) * (∏ p ∈ P6 \ S1, p) :=
              𝒢                   _ hle_rest
        _ = (∏ p ∈ S1, p) * (∏ p ∈ P6 \ S1, p) * (∏ p ∈ S1, (p - 1)) := by ring
    omega
  have h2 : (∏ p ∈ S2, p) ^ 45 ≤ n * (∏ p ∈ S2, (p - 1)) ^ 45 := by
    have hprod_le : (∏ p ∈ S2, p) ^ 44 ≤ (∏ p ∈ S2, (p - 1)) ^ 45 := by
      rw [← 𝓱              , ← 𝓱              ]
      apply 𝒷                   
      intro p hp
      have hpS : p ∈ S := (𝒰.mp                hp).1
      have hpP : p ∉ P6 := (𝒰.mp                hp).2
      have hpp : p.Prime := 𝒯                             hpS
      have hp17 : 17 ≤ p := by
        by_contra hlt
        have hall17 : ∀ q : Fin 17, q.val.Prime → q.val ∈ P6 := by decide
        exact hpP (hall17 ⟨p, by omega⟩ hpp)
      exact pow44_le_pred_pow45 p hp17
    have hS2_le_n : ∏ p ∈ S2, p ≤ n := by
      calc
        ∏ p ∈ S2, p ≤ ∏ p ∈ S, p := by
            rw [hsplit, 𝒱                 hdisj]
            exact Nat.le_mul_of_pos_left _ (𝓖               fun p hp =>
              (𝒯                             (𝓀.mp                hp).1).pos)
        _ ≤ n := prod_primeFactors_le n hn
    calc
      (∏ p ∈ S2, p) ^ 45 = (∏ p ∈ S2, p) * (∏ p ∈ S2, p) ^ 44 := by rw [pow_succ']
      _ ≤ n * (∏ p ∈ S2, (p - 1)) ^ 45 := 𝒲              hS2_le_n hprod_le
  have hbase := sigma_mul_prod_pred_le n hn
  have hbase45 : (∑ d ∈ n.divisors, d) ^ 45 * (∏ p ∈ S, (p - 1)) ^ 45 ≤
      n ^ 45 * (∏ p ∈ S, p) ^ 45 := by
    rw [← mul_pow, ← mul_pow]
    exact 𝒦                   hbase 45
  have hSpred_pos : 0 < (∏ p ∈ S, (p - 1)) ^ 45 := by
    apply 𝒸          
    apply 𝓖              
    intro p hp
    have := (𝒯                             hp).two_le
    omega
  have h1_45 : 192 ^ 45 * (∏ p ∈ S1, p) ^ 45 ≤ 1001 ^ 45 * (∏ p ∈ S1, (p - 1)) ^ 45 := by
    rw [← mul_pow, ← mul_pow]
    exact 𝒦                   h1 45
  have hS_mul : 192 ^ 45 * (∏ p ∈ S, p) ^ 45 ≤ 1001 ^ 45 * n * (∏ p ∈ S, (p - 1)) ^ 45 := by
    rw [hsplit, 𝒱                 hdisj, 𝒱                 hdisj, mul_pow, mul_pow]
    calc
      192 ^ 45 * ((∏ p ∈ S1, p) ^ 45 * (∏ p ∈ S2, p) ^ 45)
          = (192 ^ 45 * (∏ p ∈ S1, p) ^ 45) * (∏ p ∈ S2, p) ^ 45 := by ring
      _ ≤ (1001 ^ 45 * (∏ p ∈ S1, (p - 1)) ^ 45) * (n * (∏ p ∈ S2, (p - 1)) ^ 45) :=
            𝒲              h1_45 h2
      _ = 1001 ^ 45 * n * ((∏ p ∈ S1, (p - 1)) ^ 45 * (∏ p ∈ S2, (p - 1)) ^ 45) := by ring
  have hfinal : 192 ^ 45 * (∑ d ∈ n.divisors, d) ^ 45 * (∏ p ∈ S, (p - 1)) ^ 45 ≤
      1001 ^ 45 * n ^ 46 * (∏ p ∈ S, (p - 1)) ^ 45 := by
    calc
      192 ^ 45 * (∑ d ∈ n.divisors, d) ^ 45 * (∏ p ∈ S, (p - 1)) ^ 45
          = 192 ^ 45 * ((∑ d ∈ n.divisors, d) ^ 45 * (∏ p ∈ S, (p - 1)) ^ 45) := by ring
      _ ≤ 192 ^ 45 * (n ^ 45 * (∏ p ∈ S, p) ^ 45) := 𝒢                   _ hbase45
      _ = n ^ 45 * (192 ^ 45 * (∏ p ∈ S, p) ^ 45) := by ring
      _ ≤ n ^ 45 * (1001 ^ 45 * n * (∏ p ∈ S, (p - 1)) ^ 45) := 𝒢                   _ hS_mul
      _ = 1001 ^ 45 * n ^ 46 * (∏ p ∈ S, (p - 1)) ^ 45 := by rw [pow_succ]; ring
  exact 𝒳                          hfinal hSpred_pos

/-! ### 第四部分：快速素数判定、单趟计数检验、素数间隙界与小范围 `n < 3000` 检验 -/

private def smallPrimes24 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def checkDivList (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if Nat.beq m p then true else if Nat.beq (m % p) 0 then false else checkDivList m ps

private def isPrimeFast (m : ℕ) : Bool :=
  if Nat.ble 2 m then checkDivList m smallPrimes24 else false

private lemma smallPrimes24_prime : ∀ p ∈ smallPrimes24, p.Prime := by
  decide

private lemma lt97_prime_mem : ∀ p < 97, p.Prime → p ∈ smallPrimes24 := by
  have hall : ∀ p : Fin 97, p.val.Prime → p.val ∈ smallPrimes24 := by decide
  intro p hlt hp
  exact hall ⟨p, hlt⟩ hp

private lemma checkDivList_imp (m : ℕ) : ∀ l : List ℕ,
    checkDivList m l = true → (∃ p ∈ l, m = p) ∨ (∀ p ∈ l, m % p ≠ 0) := by
  intro l
  induction l with
  | nil => intro _; exact Or.inr (fun _ h => by cases h)
  | cons p ps ih =>
    intro h
    unfold checkDivList at h
    by_cases hmp : m = p
    · exact Or.inl ⟨p, 𝓒                 , hmp⟩
    · have h1 : Nat.beq m p = false := 𝒪.mpr                 (fun ht => hmp (𝒾.mp          ht))
      rw [h1] at h
      simp only [𝓁                 , ↓reduceIte] at h
      by_cases hmod : m % p = 0
      · have h2 : Nat.beq (m % p) 0 = true := 𝒾.mpr          hmod
        rw [if_pos h2] at h; cases h
      · have h2 : Nat.beq (m % p) 0 = false :=
          𝒪.mpr                 (fun ht => hmod (𝒾.mp          ht))
        rw [h2] at h
        simp only [𝓁                 , ↓reduceIte] at h
        rcases ih h with ⟨q, hq, hmq⟩ | hall
        · exact Or.inl ⟨q, 𝓎                    _ hq, hmq⟩
        · refine Or.inr fun q hq => ?_
          rcases 𝓊.mp             hq with rfl | hps
          · exact hmod
          · exact hall q hps

private lemma checkDivList_of_forall (m : ℕ) : ∀ l : List ℕ,
    (∀ p ∈ l, m = p ∨ m % p ≠ 0) → checkDivList m l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro hall
    unfold checkDivList
    by_cases hmp : m = p
    · rw [if_pos (𝒾.mpr          hmp)]
    · have h1 : Nat.beq m p = false := 𝒪.mpr                 (fun ht => hmp (𝒾.mp          ht))
      rw [h1]
      simp only [𝓁                 , ↓reduceIte]
      have hmod : m % p ≠ 0 := (hall p 𝓒                 ).resolve_left hmp
      have h2 : Nat.beq (m % p) 0 = false :=
        𝒪.mpr                 (fun ht => hmod (𝒾.mp          ht))
      rw [h2]
      simp only [𝓁                 , ↓reduceIte]
      exact ih fun q hq => hall q (𝓎                    _ hq)

private lemma isPrimeFast_iff {m : ℕ} (hm : m < 9409) :
    isPrimeFast m = true ↔ m.Prime := by
  constructor
  · intro h
    unfold isPrimeFast at h
    by_cases hm2 : 2 ≤ m
    · rw [if_pos (𝓉.mpr          hm2)] at h
      rcases checkDivList_imp m smallPrimes24 h with ⟨q, hq, hmq⟩ | hall
      · exact hmq ▸ smallPrimes24_prime q hq
      · by_contra hnp
        let p := m.minFac
        have hp : p.Prime := 𝓶                (by omega)
        have hdvd : p ∣ m := 𝓷              m
        have hsq : p * p ≤ m := by
          have := Nat.minFac_sq_le_self (by omega) hnp
          simpa [pow_two] using this
        have hp97 : p < 97 := by nlinarith
        have hpmem : p ∈ smallPrimes24 := lt97_prime_mem p hp97 hp
        exact hall p hpmem (𝓦                      hdvd)
    · have hf : Nat.ble 2 m = false := 𝒪.mpr                 (fun ht => hm2 (𝓉.mp          ht))
      rw [hf] at h; cases h
  · intro hp
    unfold isPrimeFast
    rw [if_pos (𝓉.mpr          hp.two_le)]
    apply checkDivList_of_forall
    intro q hq
    by_cases hmod : m % q = 0
    · left
      have hdvd : q ∣ m := 𝓧                      hmod
      have hqp : q.Prime := smallPrimes24_prime q hq
      rcases (𝓠             hp).mp hdvd with h1 | heq
      · exact False.elim (hqp.ne_one h1)
      · exact heq.symm
    · right; exact hmod

/-- 单趟校验多个素数计数检查点 -/
private def checkPiPoints : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, cur, acc, (t, v) :: rest =>
    let acc' := if isPrimeFast cur then acc + 1 else acc
    if cur == t then
      (acc' == v) && checkPiPoints fuel (cur + 1) acc' rest
    else
      checkPiPoints fuel (cur + 1) acc' ((t, v) :: rest)

private lemma checkPiPoints_sound : ∀ fuel cur acc pts, cur + fuel ≤ 9409 →
    acc = ((𝒩            cur).filter Nat.Prime).card →
    checkPiPoints fuel cur acc pts = true →
    ∀ p ∈ pts, 𝒜                 p.1 = p.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur acc pts _ _ hok p hp
    cases pts with
    | nil => cases hp
    | cons _ _ => simp [checkPiPoints] at hok
  | succ fuel ih =>
    intro cur acc pts hle hacc hok p hp
    cases pts with
    | nil => cases hp
    | cons hd tl =>
      rcases hd with ⟨t, v⟩
      unfold checkPiPoints at hok
      have hacc' : (if isPrimeFast cur then acc + 1 else acc) =
          ((𝒩            (cur + 1)).filter Nat.Prime).card := by
        rw [𝓋                   , 𝓌                   ]
        have hnot : cur ∉ 𝒩            cur := by simp
        have hiff := isPrimeFast_iff (m := cur) (by omega)
        by_cases hcp : cur.Prime
        · have ht : isPrimeFast cur = true := hiff.mpr hcp
          rw [if_pos ht, if_pos hcp,
            𝓈                            (fun hm => hnot (𝒥.mp                 hm).1), hacc]
        · have hf : isPrimeFast cur = false := 𝒪.mpr                 (fun ht => hcp (hiff.mp ht))
          rw [hf, if_neg hcp, hacc]; rfl
      by_cases hct : cur = t
      · subst hct
        simp only [beq_self_eq_true, ↓reduceIte, 𝒶               , beq_iff_eq] at hok
        rcases 𝓊.mp             hp with rfl | htl
        · rw [primeCounting_eq_card_filter, ← hacc', hok.1]
        · exact ih (cur + 1) _ tl (by omega) hacc' hok.2 p htl
      · have hbeq : (cur == t) = false := beq_false_of_ne hct
        rw [hbeq] at hok
        exact ih (cur + 1) _ ((t, v) :: tl) (by omega) hacc' hok p hp

private def piCheckpoints : List (ℕ × ℕ) :=
  [(379, 75), (547, 101), (653, 119), (661, 121), (709, 127), (757, 134),
   (827, 144), (991, 167), (1500, 239), (1907, 292), (2454, 363), (2500, 367),
   (2693, 392), (4348, 593), (4500, 610), (6113, 797), (8000, 1007), (8292, 1040)]

private theorem piCheckpoints_ok :
    checkPiPoints 8300 0 0 piCheckpoints = true := by
  decide +kernel

private lemma pi_checkpoint {x v : ℕ} (h : (x, v) ∈ piCheckpoints) :
    𝒜                 x = v :=
  checkPiPoints_sound 8300 0 0 piCheckpoints (by decide) (by simp) piCheckpoints_ok (x, v) h

/-- 单趟素数间隙验证器：若在 `[2, B]` 内相邻素数差均 `≤ G`，则任意两素数满足 `p' - p ≤ G * (π(p') - π(p))` -/
private def gapScanLoop (G : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, cur, lastP =>
    if isPrimeFast cur then
      Nat.ble (cur - lastP) G && gapScanLoop G n (cur + 1) cur
    else
      gapScanLoop G n (cur + 1) lastP

private lemma gapScanLoop_sound (G : ℕ) : ∀ n cur lastP : ℕ,
    cur + n ≤ 9409 → 2 ≤ lastP → lastP < cur → lastP.Prime →
    (∀ q, lastP < q → q < cur → ¬ q.Prime) →
    (∀ p p', p.Prime → p'.Prime → p < p' → p' ≤ lastP →
      p' - p ≤ G * (𝒜                 p' - 𝒜                 p)) →
    gapScanLoop G n cur lastP = true →
    ∀ p p', p.Prime → p'.Prime → p < p' → p' < cur + n →
      p' - p ≤ G * (𝒜                 p' - 𝒜                 p) := by
  intro n
  induction n with
  | zero =>
    intro cur lastP _ _ _ _ hgap hinv _ p p' hp hp' hlt hbd
    have hle : p' ≤ lastP := by
      by_contra hgt
      exact hgap p' (by omega) (by omega) hp'
    exact hinv p p' hp hp' hlt hle
  | succ n ih =>
    intro cur lastP hle hlast2 hlast_lt hlast_p hgap hinv hok
    unfold gapScanLoop at hok
    have hiff := isPrimeFast_iff (m := cur) (by omega)
    by_cases hcp : cur.Prime
    · have ht : isPrimeFast cur = true := hiff.mpr hcp
      rw [if_pos ht, 𝒶               , 𝓉         ] at hok
      have hinv' : ∀ p p', p.Prime → p'.Prime → p < p' → p' ≤ cur →
          p' - p ≤ G * (𝒜                 p' - 𝒜                 p) := by
        intro p p' hp hp' hlt hp'le
        by_cases hpeq : p' = cur
        · subst p'
          have hp_le : p ≤ lastP := by
            by_contra hgt
            exact hgap p (by omega) hlt hp
          have hpi_step : 𝒜                 lastP + 1 ≤ 𝒜                 cur :=
            primeCounting_lt_of_lt_prime hcp hlast_lt
          by_cases hpl : p = lastP
          · subst hpl
            have hdiff1 : 1 ≤ 𝒜                 cur - 𝒜                 p := by omega
            have h1 : G * 1 ≤ G * (𝒜                 cur - 𝒜                 p) :=
              𝒢                   G hdiff1
            omega
          · have hlt' : p < lastP := by omega
            have hprev := hinv p lastP hp hlast_p hlt' le_rfl
            have hmono : 𝒜                 p ≤ 𝒜                 lastP :=
              𝒞                          (le_of_lt hlt')
            have hmul : G * (𝒜                 lastP - 𝒜                 p) + G ≤
                G * (𝒜                 cur - 𝒜                 p) := by
              have : (𝒜                 lastP - 𝒜                 p) + 1 ≤
                  𝒜                 cur - 𝒜                 p := by omega
              calc
                G * (𝒜                 lastP - 𝒜                 p) + G
                    = G * ((𝒜                 lastP - 𝒜                 p) + 1) := by ring
                _ ≤ G * (𝒜                 cur - 𝒜                 p) :=
                      𝒢                   G this
            omega
        · have hp'le' : p' ≤ lastP := by
            by_contra hgt
            exact hgap p' (by omega) (by omega) hp'
          exact hinv p p' hp hp' hlt hp'le'
      have hres := ih (cur + 1) cur (by omega) hcp.two_le (by omega) hcp
        (fun q h1 h2 => by omega) hinv' hok.2
      intro p p' hp hp' hlt hbd
      exact hres p p' hp hp' hlt (by omega)
    · have hf : isPrimeFast cur = false := 𝒪.mpr                 (fun ht => hcp (hiff.mp ht))
      rw [hf] at hok
      have hgap' : ∀ q, lastP < q → q < cur + 1 → ¬ q.Prime := by
        intro q h1 h2 hqp
        by_cases hqc : q = cur
        · exact hcp (hqc ▸ hqp)
        · exact hgap q h1 (by omega) hqp
      have hres := ih (cur + 1) lastP (by omega) hlast2 (by omega) hlast_p hgap' hinv hok
      intro p p' hp hp' hlt hbd
      exact hres p p' hp hp' hlt (by omega)

private lemma gap_bound_of_scan {G B : ℕ} (hB : B + 1 ≤ 9409)
    (hok : gapScanLoop G (B - 2) 3 2 = true) :
    ∀ p p', p.Prime → p'.Prime → p < p' → p' ≤ B →
      p' - p ≤ G * (𝒜                 p' - 𝒜                 p) := by
  intro p p' hp hp' hlt hle
  by_cases hB2 : B < 3
  · have := hp.two_le; omega
  · have hres := gapScanLoop_sound G (B - 2) 3 2 (by omega) (by decide) (by decide)
      Nat.prime_two (fun q h1 h2 => by omega)
      (fun a b ha _ hab hble => by have := ha.two_le; omega) hok
    exact hres p p' hp hp' hlt (by omega)

private theorem gap_14_ok : gapScanLoop 14 377 3 2 = true := by decide +kernel
private theorem gap_18_ok : gapScanLoop 18 755 3 2 = true := by decide +kernel
private theorem gap_20_ok : gapScanLoop 20 989 3 2 = true := by decide +kernel
private theorem gap_34_ok : gapScanLoop 34 6111 3 2 = true := by decide +kernel

/-- 深度 12 完全二叉树，同时存储 `isPrime` 与 `π(x)`，用于 `O(log n)` 查询 `0..3071` -/
private inductive PiTree where
  | leaf (isP : Bool) (v : ℕ)
  | node (l r : PiTree)

private def piTreeGet : ℕ → PiTree → ℕ → Bool × ℕ
  | _, PiTree.leaf b v, _ => (b, v)
  | 0, PiTree.node l _, _ => piTreeGet 0 l 0
  | d + 1, PiTree.node l r, idx =>
    if Nat.blt idx (2 ^ d) then piTreeGet d l idx else piTreeGet d r (idx - 2 ^ d)

private def buildPiTree : ℕ → ℕ → ℕ → PiTree × ℕ
  | 0, cur, acc =>
    let b := isPrimeFast cur
    let acc' := if b then acc + 1 else acc
    (PiTree.leaf b acc', acc')
  | d + 1, cur, acc =>
    let (l, acc1) := buildPiTree d cur acc
    let (r, acc2) := buildPiTree d (cur + 2 ^ d) acc1
    (PiTree.node l r, acc2)

private lemma buildPiTree_spec : ∀ d cur acc : ℕ, cur + 2 ^ d ≤ 9409 →
    acc = ((𝒩            cur).filter Nat.Prime).card →
    (buildPiTree d cur acc).2 = ((𝒩            (cur + 2 ^ d)).filter Nat.Prime).card ∧
    ∀ idx < 2 ^ d, piTreeGet d (buildPiTree d cur acc).1 idx =
      (isPrimeFast (cur + idx), 𝒜                 (cur + idx)) := by
  intro d
  induction d with
  | zero =>
    intro cur acc hle hacc
    unfold buildPiTree
    have hacc' : (if isPrimeFast cur then acc + 1 else acc) =
        ((𝒩            (cur + 1)).filter Nat.Prime).card := by
      rw [𝓋                   , 𝓌                   ]
      have hnot : cur ∉ 𝒩            cur := by simp
      have hiff := isPrimeFast_iff (m := cur) (by omega)
      by_cases hcp : cur.Prime
      · have ht : isPrimeFast cur = true := hiff.mpr hcp
        rw [if_pos ht, if_pos hcp,
          𝓈                            (fun hm => hnot (𝒥.mp                 hm).1), hacc]
      · have hf : isPrimeFast cur = false := 𝒪.mpr                 (fun ht => hcp (hiff.mp ht))
        rw [hf, if_neg hcp, hacc]; rfl
    refine ⟨by simpa using hacc', fun idx hidx => ?_⟩
    have : idx = 0 := by omega
    subst this
    simp [piTreeGet, primeCounting_eq_card_filter, hacc']
  | succ d ih =>
    intro cur acc hle hacc
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hle' : cur + (2 ^ d + 2 ^ d) ≤ 9409 := hpow ▸ hle
    have h1 := ih cur acc (le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hle') hacc
    have h2 := ih (cur + 2 ^ d) (buildPiTree d cur acc).2 (by rw [add_assoc]; exact hle') h1.1
    unfold buildPiTree
    simp only
    refine ⟨by simpa [hpow, add_assoc] using h2.1, fun idx hidx => ?_⟩
    unfold piTreeGet
    by_cases hl : idx < 2 ^ d
    · have hblt : Nat.blt idx (2 ^ d) = true := 𝓛.mpr          hl
      rw [if_pos hblt]
      exact h1.2 idx hl
    · have hblt : Nat.blt idx (2 ^ d) = false :=
        𝒪.mpr                 (fun ht => hl (𝓛.mp          ht))
      rw [hblt]
      simp only [𝓁                 , ↓reduceIte]
      have hsub := h2.2 (idx - 2 ^ d) (by omega)
      rw [show cur + 2 ^ d + (idx - 2 ^ d) = cur + idx by omega] at hsub
      exact hsub

/-- 快速计算除数和 `σ(n)`（按 `d * d ≤ n` 成对累加，全原语运算） -/
private def sigmaFastAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, d, acc =>
    if Nat.blt n (d * d) then acc
    else
      let acc' :=
        if Nat.beq (n % d) 0 then
          if Nat.beq (d * d) n then acc + d else acc + d + n / d
        else acc
      sigmaFastAux n fuel (d + 1) acc'

private def sigmaFast (n : ℕ) : ℕ := sigmaFastAux n n 1 0

private lemma sigmaFastAux_eq (n : ℕ) : ∀ fuel d acc : ℕ, 1 ≤ d → d + fuel ≥ n + 1 →
    sigmaFastAux n fuel d acc =
      acc + ∑ k ∈ n.divisors.filter (fun k => d ≤ k ∧ k * k ≤ n),
        if k * k = n then k else k + n / k := by
  intro fuel
  induction fuel with
  | zero =>
    intro d acc hd hbd
    have hgt : d * d > n := by nlinarith
    have hempty : n.divisors.filter (fun k => d ≤ k ∧ k * k ≤ n) = ∅ := by
      rw [𝓑                                ]
      intro k hk
      have := (𝒥.mp                 hk).2
      nlinarith
    rw [sigmaFastAux, hempty, 𝓮               , add_zero]
  | succ fuel ih =>
    intro d acc hd hbd
    unfold sigmaFastAux
    by_cases hgt : n < d * d
    · rw [if_pos (𝓛.mpr          hgt)]
      have hempty : n.divisors.filter (fun k => d ≤ k ∧ k * k ≤ n) = ∅ := by
        rw [𝓑                                ]
        intro k hk
        have := (𝒥.mp                 hk).2
        nlinarith
      rw [hempty, 𝓮               , add_zero]
    · have hblt_f : Nat.blt n (d * d) = false :=
        𝒪.mpr                 (fun ht => hgt (𝓛.mp          ht))
      rw [hblt_f]
      simp only [𝓁                 , ↓reduceIte]
      rw [ih (d + 1) _ (by omega) (by omega)]
      have hsplit : n.divisors.filter (fun k => d ≤ k ∧ k * k ≤ n) =
          (if d ∈ n.divisors then {d} else ∅) ∪
            n.divisors.filter (fun k => d + 1 ≤ k ∧ k * k ≤ n) := by
        ext k
        simp only [𝒻               , 𝒥                ]
        by_cases hd_mem : d ∈ n.divisors
        · rw [if_pos hd_mem, 𝒬                   ]
          constructor
          · rintro ⟨hk, hk1, hk2⟩
            by_cases hkd : k = d
            · exact Or.inl hkd
            · exact Or.inr ⟨hk, by omega, hk2⟩
          · rintro (rfl | ⟨hk, hk1, hk2⟩)
            · exact ⟨hd_mem, le_rfl, by omega⟩
            · exact ⟨hk, by omega, hk2⟩
        · rw [if_neg hd_mem]
          simp only [𝓨                  , false_or]
          constructor
          · rintro ⟨hk, hk1, hk2⟩
            have hne : k ≠ d := fun h => hd_mem (h ▸ hk)
            exact ⟨hk, by omega, hk2⟩
          · rintro ⟨hk, hk1, hk2⟩
            exact ⟨hk, by omega, hk2⟩
      have hdisj : Disjoint (if d ∈ n.divisors then ({d} : Finset ℕ) else ∅)
          (n.divisors.filter (fun k => d + 1 ≤ k ∧ k * k ≤ n)) := by
        rw [𝒿                   ]
        intro k h1 h2
        split_ifs at h1
        · have : k = d := 𝒬.mp                    h1
          have := (𝒥.mp                 h2).2.1
          omega
        · exact False.elim (𝓨                   k h1)
      rw [hsplit, 𝓭                hdisj]
      have hn0 : n ≠ 0 := by nlinarith
      have hd_iff : Nat.beq (n % d) 0 = true ↔ d ∈ n.divisors := by
        rw [𝒾         , 𝓗               ]
        exact ⟨fun h => ⟨𝓧                      h, hn0⟩, fun h => 𝓦                      h.1⟩
      by_cases hd_mem : d ∈ n.divisors
      · have hmod : Nat.beq (n % d) 0 = true := hd_iff.mpr hd_mem
        rw [if_pos hmod, if_pos hd_mem, 𝓻                   ]
        by_cases hsq : d * d = n
        · rw [if_pos (𝒾.mpr          hsq), if_pos hsq]
          ring
        · have hbf : Nat.beq (d * d) n = false :=
            𝒪.mpr                 (fun ht => hsq (𝒾.mp          ht))
          rw [hbf, if_neg hsq]
          simp [add_assoc]
      · have hmod : Nat.beq (n % d) 0 = false := 𝒪.mpr                 (fun ht => hd_mem (hd_iff.mp ht))
        rw [if_neg hd_mem, hmod]
        simp

private lemma sigmaFast_eq {n : ℕ} (hn : 1 ≤ n) :
    sigmaFast n = ∑ d ∈ n.divisors, d := by
  unfold sigmaFast
  rw [sigmaFastAux_eq n n 1 0 le_rfl (by omega), zero_add]
  let S_le := n.divisors.filter fun k => k * k ≤ n
  let S_lt := n.divisors.filter fun k => k * k < n
  let S_gt := n.divisors.filter fun k => n < k * k
  have hS1 : n.divisors.filter (fun k => 1 ≤ k ∧ k * k ≤ n) = S_le := by
    ext k
    simp only [𝒥                , S_le]
    constructor
    · rintro ⟨hk, _, h2⟩; exact ⟨hk, h2⟩
    · rintro ⟨hk, h2⟩; exact ⟨hk, 𝓆                       hk, h2⟩
  rw [hS1]
  have hsum_split : (∑ k ∈ S_le, if k * k = n then k else k + n / k) =
      (∑ k ∈ S_le, k) + ∑ k ∈ S_lt, (n / k) := by
    have hrewrite : (∑ k ∈ S_le, if k * k = n then k else k + n / k) =
        ∑ k ∈ S_le, (k + if k * k < n then n / k else 0) := by
      apply 𝔀                rfl
      intro k hk
      have hle := (𝒥.mp                 hk).2
      by_cases heq : k * k = n
      · rw [if_pos heq, if_neg (by omega), add_zero]
      · rw [if_neg heq, if_pos (by omega)]
    rw [hrewrite, 𝔂                     , ← 𝓿                ]
    congr 2
    ext k
    simp only [𝒥                , S_le, S_lt]
    constructor
    · rintro ⟨⟨hk, _⟩, hlt⟩; exact ⟨hk, hlt⟩
    · rintro ⟨hk, hlt⟩; exact ⟨⟨hk, le_of_lt hlt⟩, hlt⟩
  rw [hsum_split]
  have hbij : ∑ k ∈ S_lt, (n / k) = ∑ k ∈ S_gt, k := by
    refine 𝔁              (fun k _ => n / k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk1 := 𝒥.mp                 hk
      have hdvd : k ∣ n := 𝓇                       hk1.1
      have hpos : 0 < k := 𝓆                       hk1.1
      have hmul : k * (n / k) = n := 𝓃                   hdvd
      refine 𝒥.mpr                 ⟨𝓗.mpr                ⟨𝓰                  hdvd, by omega⟩, ?_⟩
      have hlt : k < n / k := by nlinarith
      nlinarith
    · intro a ha b hb hab
      have ha1 := 𝓃                   (𝓇                       (𝒥.mp                 ha).1)
      have hb1 := 𝓃                   (𝓇                       (𝒥.mp                 hb).1)
      have hpos : 0 < n / a := by
        have := (𝒥.mp                 ha).2
        have := 𝓆                       (𝒥.mp                 ha).1
        nlinarith
      rw [hab] at ha1
      have hpos' : 0 < n / b := hab ▸ hpos
      exact Nat.eq_of_mul_eq_mul_right hpos' (ha1.trans hb1.symm)
    · intro m hm
      have hm1 := 𝒥.mp                 hm
      have hdvd : m ∣ n := 𝓇                       hm1.1
      have hmul : m * (n / m) = n := 𝓃                   hdvd
      have hmpos : 0 < m := 𝓆                       hm1.1
      have hdiv_pos : 0 < n / m := by nlinarith
      refine ⟨n / m, 𝒥.mpr                 ⟨𝓗.mpr               
        ⟨𝓰                  hdvd, by omega⟩, ?_⟩, ?_⟩
      · have hlt : n / m < m := by nlinarith
        nlinarith
      · exact Nat.div_div_self hdvd (by omega)
    · intro _ _; rfl
  rw [hbij]
  have hunion : n.divisors = S_le ∪ S_gt := by
    ext k; simp only [𝒻               , 𝒥                , S_le, S_gt]
    constructor
    · intro hk; rcases le_or_gt (k * k) n with h | h
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr ⟨hk, h⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint S_le S_gt := by
    rw [𝒿                   ]
    intro k h1 h2
    have := (𝒥.mp                 h1).2
    have := (𝒥.mp                 h2).2
    omega
  rw [hunion, 𝓭                hdisj]

/-- 检查 `n < 3000` 内不存在两组不同素数分解（利用 `p < 661`） -/
private def primesLt661 : List (ℕ × ℕ) :=
  let rec go : ℕ → ℕ → ℕ → List (ℕ × ℕ)
    | 0, _, _ => []
    | fuel + 1, cur, acc =>
      if isPrimeFast cur then
        let acc' := acc + 1
        if 3 ≤ cur then (cur, acc') :: go fuel (cur + 1) acc' else go fuel (cur + 1) acc'
      else
        go fuel (cur + 1) acc
  go 661 0 0

private lemma primesLt661_mem : ∀ p, p.Prime → 3 ≤ p → p < 661 →
    (p, 𝒜                 p) ∈ primesLt661 := by
  have haux : ∀ fuel cur acc : ℕ, cur + fuel ≤ 661 →
      acc = ((𝒩            cur).filter Nat.Prime).card →
      ∀ p, p.Prime → 3 ≤ p → cur ≤ p → p < cur + fuel →
        (p, 𝒜                 p) ∈ primesLt661.go fuel cur acc := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ h1 h2; omega
    | succ fuel ih =>
      intro cur acc hle hacc p hp hp3 hlo hhi
      unfold primesLt661.go
      have hiff := isPrimeFast_iff (m := cur) (by omega)
      have hacc' : (if isPrimeFast cur then acc + 1 else acc) =
          ((𝒩            (cur + 1)).filter Nat.Prime).card := by
        rw [𝓋                   , 𝓌                   ]
        have hnot : cur ∉ 𝒩            cur := by simp
        by_cases hcp : cur.Prime
        · have ht : isPrimeFast cur = true := hiff.mpr hcp
          rw [if_pos ht, if_pos hcp,
            𝓈                            (fun hm => hnot (𝒥.mp                 hm).1), hacc]
        · have hf : isPrimeFast cur = false := 𝒪.mpr                 (fun ht => hcp (hiff.mp ht))
          rw [hf, if_neg hcp, hacc]; rfl
      by_cases hcp : cur.Prime
      · have ht : isPrimeFast cur = true := hiff.mpr hcp
        rw [if_pos ht]
        have hacc1 : acc + 1 = ((𝒩            (cur + 1)).filter Nat.Prime).card := by
          simpa [ht] using hacc'
        by_cases hcur3 : 3 ≤ cur
        · rw [if_pos hcur3]
          by_cases hpeq : p = cur
          · subst hpeq
            rw [primeCounting_eq_card_filter, ← hacc1]
            exact 𝓒                 
          · exact 𝓎                    _ (ih (cur + 1) (acc + 1) (by omega) hacc1 p hp hp3 (by omega) (by omega))
        · rw [if_neg hcur3]
          exact ih (cur + 1) (acc + 1) (by omega) hacc1 p hp hp3 (by omega) (by omega)
      · have hf : isPrimeFast cur = false := 𝒪.mpr                 (fun ht => hcp (hiff.mp ht))
        rw [hf]
        have hacc0 : acc = ((𝒩            (cur + 1)).filter Nat.Prime).card := by
          simpa [hf] using hacc'
        have hne : p ≠ cur := fun h => hcp (h ▸ hp)
        exact ih (cur + 1) acc (by omega) hacc0 p hp hp3 (by omega) (by omega)
  intro p hp hp3 hlt
  exact haux 661 0 0 le_rfl (by simp) p hp hp3 (Nat.zero_le p) hlt

private def countHits (tree : PiTree) (n sig : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, pip) :: rest =>
    let restCnt := countHits tree n sig rest
    if Nat.ble (2 * p) n && Nat.beq (sig % pip) 0 then
      let info := piTreeGet 12 tree (n - p)
      if info.1 && Nat.beq (pip * info.2) sig then restCnt + 1 else restCnt
    else
      restCnt

private lemma countHits_ge_two {tree : PiTree} {n sig : ℕ} {l : List (ℕ × ℕ)}
    {a b : ℕ × ℕ} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b)
    (hpredA : Nat.ble (2 * a.1) n = true ∧ (piTreeGet 12 tree (n - a.1)).1 = true ∧
      Nat.beq (a.2 * (piTreeGet 12 tree (n - a.1)).2) sig = true)
    (hpredB : Nat.ble (2 * b.1) n = true ∧ (piTreeGet 12 tree (n - b.1)).1 = true ∧
      Nat.beq (b.2 * (piTreeGet 12 tree (n - b.1)).2) sig = true)
    (hnodup : l.Nodup) :
    2 ≤ countHits tree n sig l := by
  have hmod_of_mul : ∀ x y : ℕ, Nat.beq (x * y) sig = true → Nat.beq (sig % x) 0 = true := by
    intro x y h
    have heq : x * y = sig := 𝒾.mp          h
    exact 𝒾.mpr          (by rw [← heq, Nat.mul_mod_right])
  have hge1 : ∀ (ls : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ ls →
      Nat.ble (2 * x.1) n = true → (piTreeGet 12 tree (n - x.1)).1 = true →
      Nat.beq (x.2 * (piTreeGet 12 tree (n - x.1)).2) sig = true →
      1 ≤ countHits tree n sig ls := by
    intro ls x hx h1 h2 h3
    induction ls with
    | nil => cases hx
    | cons y ys ihy =>
      unfold countHits
      dsimp only
      rcases 𝓊.mp             hx with rfl | hys
      · rw [if_pos (by rw [𝒶               ]; exact ⟨h1, hmod_of_mul _ _ h3⟩),
          if_pos (by rw [𝒶               ]; exact ⟨h2, h3⟩)]; omega
      · have := ihy hys; split_ifs <;> omega
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    rcases 𝔉.mp               hnodup with ⟨hnot, htl_nd⟩
    unfold countHits
    dsimp only
    rcases 𝓊.mp             ha with rfl | hatl <;> rcases 𝓊.mp             hb with hbh | hbtl
    · exact False.elim (hne hbh.symm)
    · rw [if_pos (by rw [𝒶               ]; exact ⟨hpredA.1, hmod_of_mul _ _ hpredA.2.2⟩),
        if_pos (by rw [𝒶               ]; exact ⟨hpredA.2.1, hpredA.2.2⟩)]
      have := hge1 tl b hbtl hpredB.1 hpredB.2.1 hpredB.2.2
      omega
    · subst hbh
      rw [if_pos (by rw [𝒶               ]; exact ⟨hpredB.1, hmod_of_mul _ _ hpredB.2.2⟩),
        if_pos (by rw [𝒶               ]; exact ⟨hpredB.2.1, hpredB.2.2⟩)]
      have := hge1 tl a hatl hpredA.1 hpredA.2.1 hpredA.2.2
      omega
    · have := ih hatl hbtl htl_nd
      split_ifs <;> omega

private lemma primesLt661_nodup : primesLt661.Nodup := by
  decide +kernel

private def checkSmallRange (tree : PiTree) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, n =>
    Nat.ble (countHits tree n (sigmaFast n) primesLt661) 1 && checkSmallRange tree fuel (n + 2)

private lemma checkSmallRange_sound (tree : PiTree) : ∀ fuel start : ℕ,
    checkSmallRange tree fuel start = true →
    ∀ k < fuel, countHits tree (start + 2 * k) (sigmaFast (start + 2 * k)) primesLt661 ≤ 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hk; omega
  | succ fuel ih =>
    intro start hok k hk
    unfold checkSmallRange at hok
    rw [𝒶               , 𝓉         ] at hok
    cases k with
    | zero => simpa using hok.1
    | succ k =>
      have := ih (start + 2) hok.2 k (by omega)
      simpa [show start + 2 + 2 * k = start + 2 * (k + 1) by omega] using this

private def piTree3000 : PiTree := (buildPiTree 12 0 0).1

private theorem smallRange_ok : checkSmallRange piTree3000 1495 10 = true := by
  decide +kernel

private lemma no_two_sols_lt_3000 {n p q p' q' : ℕ}
    (hn : n < 3000) (hD1 : D n p q) (hD2 : D n p' q')
    (hp3 : 3 ≤ p) (hlt : p < p') (heven : Even n) : False := by
  have hn10 : 10 ≤ n := by
    have hp'5 : 5 ≤ p' := by
      have hp'p := hD2.1
      have : p' ≠ 4 := fun h => by subst h; norm_num at hp'p
      omega
    have hq'5 : 5 ≤ q' := by
      have := hD2.2.2.1
      omega
    have := hD2.2.2.2.1
    omega
  have hp'_lt661 : p' < 661 := by
    by_contra hge
    have hge661 : 661 ≤ p' := by omega
    have hpi661 : 𝒜                 661 = 121 := pi_checkpoint (by decide)
    have hpip' : 121 ≤ 𝒜                 p' := hpi661 ▸ 𝒞                          hge661
    have hpiq' : 121 ≤ 𝒜                 q' :=
      le_trans hpip' (𝒞                          hD2.2.2.1)
    have hsig : 16 * (∑ d ∈ n.divisors, d) ≤ 77 * n := sigma_le_30030 (by omega) (by omega)
    have hprod : 121 * 121 ≤ ∑ d ∈ n.divisors, d := by
      rw [← hD2.2.2.2.2]
      exact 𝒲              hpip' hpiq'
    omega
  have hp_lt661 : p < 661 := lt_trans hlt hp'_lt661
  have hp_mem : (p, 𝒜                 p) ∈ primesLt661 := primesLt661_mem p hD1.1 hp3 hp_lt661
  have hp'_mem : (p', 𝒜                 p') ∈ primesLt661 :=
    primesLt661_mem p' hD2.1 (by omega) hp'_lt661
  have htree := (buildPiTree_spec 12 0 0 (by decide) (by simp)).2
  have hq_eq : q = n - p := by have := hD1.2.2.2.1; omega
  have hq'_eq : q' = n - p' := by have := hD2.2.2.2.1; omega
  have hsig_eq : sigmaFast n = ∑ d ∈ n.divisors, d := sigmaFast_eq (by omega)
  have hpred1 : Nat.ble (2 * p) n = true ∧ (piTreeGet 12 piTree3000 (n - p)).1 = true ∧
      Nat.beq (𝒜                 p * (piTreeGet 12 piTree3000 (n - p)).2) (sigmaFast n) = true := by
    have htq := htree (n - p) (by omega)
    simp only [zero_add] at htq
    change Nat.ble (2 * p) n = true ∧ (piTreeGet 12 (buildPiTree 12 0 0).1 (n - p)).1 = true ∧
      Nat.beq (𝒜                 p * (piTreeGet 12 (buildPiTree 12 0 0).1 (n - p)).2) (sigmaFast n) = true
    rw [htq]
    refine ⟨𝓉.mpr          (by have := hD1.2.2.1; have := hD1.2.2.2.1; omega), ?_, ?_⟩
    · exact (isPrimeFast_iff (by omega)).mpr (hq_eq ▸ hD1.2.1)
    · exact 𝒾.mpr          (by rw [← hq_eq, hsig_eq, hD1.2.2.2.2])
  have hpred2 : Nat.ble (2 * p') n = true ∧ (piTreeGet 12 piTree3000 (n - p')).1 = true ∧
      Nat.beq (𝒜                 p' * (piTreeGet 12 piTree3000 (n - p')).2) (sigmaFast n) = true := by
    have htq := htree (n - p') (by omega)
    simp only [zero_add] at htq
    change Nat.ble (2 * p') n = true ∧ (piTreeGet 12 (buildPiTree 12 0 0).1 (n - p')).1 = true ∧
      Nat.beq (𝒜                 p' * (piTreeGet 12 (buildPiTree 12 0 0).1 (n - p')).2) (sigmaFast n) = true
    rw [htq]
    refine ⟨𝓉.mpr          (by have := hD2.2.2.1; have := hD2.2.2.2.1; omega), ?_, ?_⟩
    · exact (isPrimeFast_iff (by omega)).mpr (hq'_eq ▸ hD2.2.1)
    · exact 𝒾.mpr          (by rw [← hq'_eq, hsig_eq, hD2.2.2.2.2])
  have hge2 : 2 ≤ countHits piTree3000 n (sigmaFast n) primesLt661 :=
    countHits_ge_two hp_mem hp'_mem (fun h => by have := congrArg Prod.fst h; omega)
      hpred1 hpred2 primesLt661_nodup
  obtain ⟨k, hk⟩ := heven
  have hidx : n = 10 + 2 * (k - 5) := by omega
  have hle1 := checkSmallRange_sound piTree3000 1495 10 smallRange_ok (k - 5) (by omega)
  rw [← hidx] at hle1
  omega

/-! ### 第五部分：大范围 `n ≥ 2^30` 与中等区间 `3000 ≤ n < 2^30` 排除 -/

private lemma pow2_split (L : ℕ) (hL : 31 ≤ L) :
    (2 ^ (L - 2)) ^ 45 * (4 ^ 45 * 2 ^ L) = (2 ^ L) ^ 46 := by
  have h4 : 4 ^ 45 = 2 ^ 90 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hexp : (L - 2) * 45 + (90 + L) = L * 46 := by omega
  rw [hexp]

private lemma bound_M45 {L n M piq : ℕ} (hL31 : 31 ≤ L) (h2hi : n < 2 ^ L)
    (hpiq_lb : 999 * 2 ^ (L - 2) ≤ 1000 * (L - 1) * piq)
    (hsig45 : 192 ^ 45 * (M * piq) ^ 45 ≤ 1001 ^ 45 * n ^ 46) :
    M ^ 45 ≤ (21 * (L - 1)) ^ 45 * 2 ^ L := by
  have hpow2 : (2 ^ (L - 2)) ^ 45 * (4 ^ 45 * 2 ^ L) = (2 ^ L) ^ 46 := pow2_split L hL31
  have hcoef : 1001 * 1000 * 4 ≤ 21 * (192 * 999) := by decide
  have hmul : (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 * M ^ 45 ≤
      (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 * ((21 * (L - 1)) ^ 45 * 2 ^ L) := by
    have h0 : (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 * M ^ 45 =
        (192 * 999 * 2 ^ (L - 2)) ^ 45 * M ^ 45 := by
      rw [← mul_pow]
    have h1 : (192 * 999 * 2 ^ (L - 2)) ^ 45 * M ^ 45 ≤
        (1000 * (L - 1)) ^ 45 * (192 ^ 45 * (M * piq) ^ 45) := by
      have hstep : (999 * 2 ^ (L - 2)) ^ 45 ≤ (1000 * (L - 1) * piq) ^ 45 :=
        𝒦                   hpiq_lb 45
      have h1a : (192 * 999 * 2 ^ (L - 2)) ^ 45 * M ^ 45 =
          192 ^ 45 * M ^ 45 * (999 * 2 ^ (L - 2)) ^ 45 := by
        rw [mul_assoc 192 999 _, mul_pow 192 (999 * 2 ^ (L - 2)) 45]
        exact mul_right_comm _ _ _
      have h1b : 192 ^ 45 * M ^ 45 * (1000 * (L - 1) * piq) ^ 45 =
          (1000 * (L - 1)) ^ 45 * (192 ^ 45 * (M * piq) ^ 45) := by
        rw [mul_pow (1000 * (L - 1)) piq 45, mul_pow M piq 45]
        generalize (192 ^ 45 : ℕ) = A
        generalize (M ^ 45 : ℕ) = B
        generalize ((1000 * (L - 1)) ^ 45 : ℕ) = C
        generalize (piq ^ 45 : ℕ) = D
        ring
      calc
        (192 * 999 * 2 ^ (L - 2)) ^ 45 * M ^ 45
            = 192 ^ 45 * M ^ 45 * (999 * 2 ^ (L - 2)) ^ 45 := h1a
        _ ≤ 192 ^ 45 * M ^ 45 * (1000 * (L - 1) * piq) ^ 45 :=
              𝒢                   _ hstep
        _ = (1000 * (L - 1)) ^ 45 * (192 ^ 45 * (M * piq) ^ 45) := h1b
    have h2 : (1000 * (L - 1)) ^ 45 * (192 ^ 45 * (M * piq) ^ 45) ≤
        (1000 * (L - 1) * 1001) ^ 45 * (2 ^ L) ^ 46 := by
      have h2b : (1000 * (L - 1)) ^ 45 * (1001 ^ 45 * (2 ^ L) ^ 46) =
          (1000 * (L - 1) * 1001) ^ 45 * (2 ^ L) ^ 46 := by
        rw [← mul_assoc, ← mul_pow]
      calc
        (1000 * (L - 1)) ^ 45 * (192 ^ 45 * (M * piq) ^ 45)
            ≤ (1000 * (L - 1)) ^ 45 * (1001 ^ 45 * n ^ 46) := 𝒢                   _ hsig45
        _ ≤ (1000 * (L - 1)) ^ 45 * (1001 ^ 45 * (2 ^ L) ^ 46) :=
              𝒢                   _ (𝒢                   _ (𝒦                   (le_of_lt h2hi) 46))
        _ = (1000 * (L - 1) * 1001) ^ 45 * (2 ^ L) ^ 46 := h2b
    have h3 : (1000 * (L - 1) * 1001) ^ 45 * (2 ^ L) ^ 46 ≤
        (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 * ((21 * (L - 1)) ^ 45 * 2 ^ L) := by
      rw [← hpow2]
      have hc45 : (1001 * 1000 * 4) ^ 45 ≤ (21 * (192 * 999)) ^ 45 :=
        𝒦                   hcoef 45
      have h3a : (1000 * (L - 1) * 1001) ^ 45 * ((2 ^ (L - 2)) ^ 45 * (4 ^ 45 * 2 ^ L)) =
          (1001 * 1000 * 4) ^ 45 * ((L - 1) ^ 45 * (2 ^ (L - 2)) ^ 45 * 2 ^ L) := by
        rw [show 1000 * (L - 1) * 1001 = (1001 * 1000) * (L - 1) by ring,
          mul_pow (1001 * 1000) (L - 1) 45, mul_pow (1001 * 1000) 4 45]
        generalize ((1001 * 1000) ^ 45 : ℕ) = A
        generalize ((L - 1) ^ 45 : ℕ) = B
        generalize ((2 ^ (L - 2)) ^ 45 : ℕ) = C
        generalize (4 ^ 45 : ℕ) = D
        generalize (2 ^ L : ℕ) = E
        ring
      have h3b : (21 * (192 * 999)) ^ 45 * ((L - 1) ^ 45 * (2 ^ (L - 2)) ^ 45 * 2 ^ L) =
          (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 * ((21 * (L - 1)) ^ 45 * 2 ^ L) := by
        rw [mul_pow 21 (192 * 999) 45, mul_pow 21 (L - 1) 45]
        generalize (21 ^ 45 : ℕ) = A
        generalize ((192 * 999) ^ 45 : ℕ) = B
        generalize ((L - 1) ^ 45 : ℕ) = C
        generalize ((2 ^ (L - 2)) ^ 45 : ℕ) = D
        generalize (2 ^ L : ℕ) = E
        ring
      calc
        (1000 * (L - 1) * 1001) ^ 45 * ((2 ^ (L - 2)) ^ 45 * (4 ^ 45 * 2 ^ L))
            = (1001 * 1000 * 4) ^ 45 * ((L - 1) ^ 45 * (2 ^ (L - 2)) ^ 45 * 2 ^ L) := h3a
        _ ≤ (21 * (192 * 999)) ^ 45 * ((L - 1) ^ 45 * (2 ^ (L - 2)) ^ 45 * 2 ^ L) :=
              𝒵                    _ hc45
        _ = (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 * ((21 * (L - 1)) ^ 45 * 2 ^ L) := h3b
    calc
      (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 * M ^ 45
          = (192 * 999 * 2 ^ (L - 2)) ^ 45 * M ^ 45 := h0
      _ ≤ (1000 * (L - 1)) ^ 45 * (192 ^ 45 * (M * piq) ^ 45) := h1
      _ ≤ (1000 * (L - 1) * 1001) ^ 45 * (2 ^ L) ^ 46 := h2
      _ ≤ (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 * ((21 * (L - 1)) ^ 45 * 2 ^ L) := h3
  have hpos_m : 0 < (192 * 999) ^ 45 * (2 ^ (L - 2)) ^ 45 :=
    𝓙           (𝒸           (by decide)) (𝒸           (𝒸           (by decide)))
  exact Nat.le_of_mul_le_mul_left hmul hpos_m

private lemma case_large_step : ∀ L : ℕ, 31 ≤ L →
    (441000 * L ^ 4) ^ 45 < 999 ^ 45 * 2 ^ (43 * L - 45) := by
  intro L hL
  induction L, hL using 𝓘                with
  | base => decide +kernel
  | succ k hk ih =>
    have hstep : 32 ^ 180 < 2 ^ 43 * 31 ^ 180 := by decide +kernel
    have hratio : (k + 1) ^ 180 * 31 ^ 180 ≤ k ^ 180 * 32 ^ 180 := by
      rw [← mul_pow, ← mul_pow]
      exact 𝒦                   (by omega) 180
    have hpow_lhs : (441000 * (k + 1) ^ 4) ^ 45 * k ^ 180 =
        (441000 * k ^ 4) ^ 45 * (k + 1) ^ 180 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      exact mul_right_comm _ _ _
    have hexp : 43 * (k + 1) - 45 = (43 * k - 45) + 43 := by omega
    rw [hexp, pow_add]
    have hk_pos : 0 < k ^ 180 := 𝒸           (by omega)
    have h32_pos : 0 < 32 ^ 180 := 𝒸           (by decide)
    have h999_pos : 0 < 999 ^ 45 := 𝒸           (by decide)
    have h2_pos : 0 < 2 ^ (43 * k - 45) := 𝒸           (by decide)
    have hmul : (441000 * (k + 1) ^ 4) ^ 45 * (31 ^ 180 * k ^ 180) <
        999 ^ 45 * (2 ^ (43 * k - 45) * 2 ^ 43) * (31 ^ 180 * k ^ 180) := by
      have hA : (441000 * (k + 1) ^ 4) ^ 45 * (31 ^ 180 * k ^ 180) =
          (441000 * k ^ 4) ^ 45 * ((k + 1) ^ 180 * 31 ^ 180) := by
        rw [mul_comm (31 ^ 180) (k ^ 180), ← mul_assoc, hpow_lhs, mul_assoc]
      have hB : (999 ^ 45 * 2 ^ (43 * k - 45)) * (k ^ 180 * (2 ^ 43 * 31 ^ 180)) =
          999 ^ 45 * (2 ^ (43 * k - 45) * 2 ^ 43) * (31 ^ 180 * k ^ 180) := by
        generalize (999 ^ 45 : ℕ) = A
        generalize (2 ^ (43 * k - 45) : ℕ) = B
        generalize (k ^ 180 : ℕ) = C
        generalize (2 ^ 43 : ℕ) = D
        generalize (31 ^ 180 : ℕ) = E
        ring
      calc
        (441000 * (k + 1) ^ 4) ^ 45 * (31 ^ 180 * k ^ 180)
            = (441000 * k ^ 4) ^ 45 * ((k + 1) ^ 180 * 31 ^ 180) := hA
        _ ≤ (441000 * k ^ 4) ^ 45 * (k ^ 180 * 32 ^ 180) := 𝒢                   _ hratio
        _ < (999 ^ 45 * 2 ^ (43 * k - 45)) * (k ^ 180 * 32 ^ 180) :=
              Nat.mul_lt_mul_of_pos_right ih (𝓙           hk_pos h32_pos)
        _ < (999 ^ 45 * 2 ^ (43 * k - 45)) * (k ^ 180 * (2 ^ 43 * 31 ^ 180)) :=
              𝓜                         
                (𝓜                          hstep hk_pos)
                (𝓙           h999_pos h2_pos)
        _ = 999 ^ 45 * (2 ^ (43 * k - 45) * 2 ^ 43) * (31 ^ 180 * k ^ 180) := hB
    exact Nat.lt_of_mul_lt_mul_right hmul

private lemma two_pow_ge_1000_mul : ∀ L : ℕ, 31 ≤ L → 1000 * (L - 1) ≤ 2 ^ (L - 2) := by
  intro L hL
  induction L, hL using 𝓘                with
  | base => decide
  | succ k hk ih =>
    have heq : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [heq, pow_succ]
    omega

private lemma no_two_sols_ge_2pow30 {n p q p' q' : ℕ}
    (hn : 2 ^ 30 ≤ n) (hD1 : D n p q) (hD2 : D n p' q')
    (hp3 : 3 ≤ p) (hlt : p < p') (hrel : 3 * 𝒜                 q' ≤ 𝒜                 p * (p' - p + 2)) :
    False := by
  let L := Nat.log 2 n + 1
  have hL31 : 31 ≤ L := by
    have : 30 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    dsimp [L]; omega
  have h2lo : 2 ^ (L - 1) ≤ n := by
    have hLm1 : L - 1 = Nat.log 2 n := Nat.add_sub_cancel _ 1
    rw [hLm1]
    exact 𝓬                   2 (by omega)
  have h2hi : n < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  have hq'_ge : 2 ^ (L - 2) ≤ q' := by
    have : 2 * q' ≥ n := by have := hD2.2.2.1; have := hD2.2.2.2.1; omega
    have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
      rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
    omega
  have hcheb_q : 2 ^ (L - 2) ≤ (L - 1) * (𝒜                 q' + 1) := by
    have h1 := chebyshev_nat (x := 2 ^ (L - 2)) (L := L - 1)
      (by
        have : 2 ^ 29 ≤ 2 ^ (L - 2) := 𝓂                    (by decide) (by omega)
        omega)
      (by
        have hdiv : 2 * (2 ^ (L - 2) / 2) = 2 ^ (L - 2) := by
          have : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := by
            rw [show L - 2 = (L - 3) + 1 by omega, pow_succ']
          omega
        have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
          rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
        have hpos : 1 ≤ 2 ^ (L - 2) := Nat.one_le_pow _ _ (by decide)
        omega)
    have hdiv : 2 * (2 ^ (L - 2) / 2) = 2 ^ (L - 2) := by
      have : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := by
        rw [show L - 2 = (L - 3) + 1 by omega, pow_succ']
      omega
    rw [hdiv] at h1
    exact le_trans h1 (𝒢                   _ (𝓐                    (𝒞                          hq'_ge) 1))
  have hpiq_lb : 999 * 2 ^ (L - 2) ≤ 1000 * (L - 1) * 𝒜                 q' := by
    have h1000 := two_pow_ge_1000_mul L hL31
    nlinarith
  let M := 𝒜                 p'
  have hM3 : 3 ≤ M := by
    have hp'5 : 5 ≤ p' := by
      have := hD2.1
      have : p' ≠ 4 := fun h => by subst h; norm_num at this
      omega
    have hpi5 : 𝒜                 5 = 3 := by decide
    exact hpi5 ▸ 𝒞                          hp'5
  have hcheb_p : p' - 1 ≤ L * (M + 1) := by
    have hp'odd : Odd p' := hD2.1.odd_of_ne_two (by omega)
    have hdiv : 2 * (p' / 2) = p' - 1 := by obtain ⟨t, ht⟩ := hp'odd; omega
    have hle : 2 * (p' / 2) + 1 ≤ 2 ^ L := by
      have : p' < n := by have := hD2.2.2.1; have := hD2.2.2.2.1; omega
      omega
    have h := chebyshev_nat (x := p') (L := L) hD2.1.two_le hle
    simpa [M, hdiv] using h
  have hp'_le : 2 * p' ≤ 3 * L * M := by
    have hp'1 : 1 ≤ p' := hD2.1.one_le
    zify [hp'1] at hcheb_p ⊢
    nlinarith
  have h2piq : 2 * 𝒜                 q' ≤ L * M ^ 2 := by
    have hpip : 𝒜                 p < M := primeCounting_lt_of_lt_prime hD2.1 hlt
    have h3piq : 3 * 𝒜                 q' ≤ M * p' := by
      have : p' - p + 2 ≤ p' := by omega
      calc
        3 * 𝒜                 q' ≤ 𝒜                 p * (p' - p + 2) := hrel
        _ ≤ M * p' := 𝒲              (le_of_lt hpip) this
    nlinarith
  -- 预先完成所有与 L 有关的纯线性指数算术（避免后续出现 45 次幂时触发 omega 展开）
  have hLsub : L - 1 ≤ L := by omega
  have h2m : 2 * 2 ^ (L - 2) = 2 ^ (L - 1) := by
    rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
  have hexp1 : (L - 1) * 45 = 45 * L - 45 := by omega
  have hexp2 : 45 * L - 45 = (43 * L - 45) + 2 * L := by omega
  -- 由 sigma_pow45_le 导出 M^45 ≤ (21 * (L - 1))^45 * 2^L
  have hM45 : M ^ 45 ≤ (21 * (L - 1)) ^ 45 * 2 ^ L := by
    have hsig45 := sigma_pow45_le (n := n) (by omega)
    rw [← hD2.2.2.2.2] at hsig45
    exact bound_M45 hL31 h2hi hpiq_lb hsig45
  -- 将 2 * π(q') ≤ L * M^2 升至 45 次幂，导出与 case_large_step 的矛盾
  have hLHS : 999 ^ 45 * 2 ^ (45 * L - 45) ≤ (1000 * (L - 1) * (2 * 𝒜                 q')) ^ 45 := by
    have hmul2 : 2 * (999 * 2 ^ (L - 2)) ≤ 1000 * (L - 1) * (2 * 𝒜                 q') := by
      have h := 𝒢                   2 hpiq_lb
      rw [show 2 * (1000 * (L - 1) * 𝒜                 q') =
          1000 * (L - 1) * (2 * 𝒜                 q') by ring] at h
      exact h
    have hstep : (2 * (999 * 2 ^ (L - 2))) ^ 45 ≤
        (1000 * (L - 1) * (2 * 𝒜                 q')) ^ 45 :=
      𝒦                   hmul2 45
    have hpow_eq : (2 * (999 * 2 ^ (L - 2))) ^ 45 = 999 ^ 45 * 2 ^ (45 * L - 45) := by
      calc
        (2 * (999 * 2 ^ (L - 2))) ^ 45 = (999 * (2 * 2 ^ (L - 2))) ^ 45 := by congr 1; ring
        _ = (999 * 2 ^ (L - 1)) ^ 45 := by rw [h2m]
        _ = 999 ^ 45 * (2 ^ (L - 1)) ^ 45 := by rw [mul_pow]
        _ = 999 ^ 45 * 2 ^ (45 * L - 45) := by rw [← pow_mul, hexp1]
    rwa [hpow_eq] at hstep
  have hRHS : (1000 * (L - 1) * (2 * 𝒜                 q')) ^ 45 ≤
      (441000 * L ^ 4) ^ 45 * 2 ^ (2 * L) := by
    have hM90 : (M ^ 2) ^ 45 ≤ ((21 * (L - 1)) ^ 45 * 2 ^ L) ^ 2 := by
      rw [← pow_mul, mul_comm 2 45, pow_mul]
      exact 𝒦                   hM45 2
    have h1 : (1000 * (L - 1) * (2 * 𝒜                 q')) ^ 45 ≤
        (1000 * (L - 1) * L) ^ 45 * (M ^ 2) ^ 45 := by
      rw [← mul_pow]
      apply 𝒦                  
      calc
        1000 * (L - 1) * (2 * 𝒜                 q') ≤ 1000 * (L - 1) * (L * M ^ 2) :=
          𝒢                   _ h2piq
        _ = 1000 * (L - 1) * L * M ^ 2 := by ring
    have h441 : 1000 * (L - 1) * L * (21 * (L - 1)) ^ 2 = 441000 * (L - 1) ^ 3 * L := by ring
    have hmid : (1000 * (L - 1) * L) ^ 45 * ((21 * (L - 1)) ^ 45 * 2 ^ L) ^ 2 =
        (441000 * (L - 1) ^ 3 * L) ^ 45 * 2 ^ (2 * L) := by
      rw [mul_pow ((21 * (L - 1)) ^ 45) (2 ^ L) 2, ← pow_mul (21 * (L - 1)) 45 2, mul_comm 45 2,
        pow_mul, ← mul_assoc, ← mul_pow, h441, ← pow_mul (2 : ℕ) L 2, mul_comm L 2]
    calc
      (1000 * (L - 1) * (2 * 𝒜                 q')) ^ 45
          ≤ (1000 * (L - 1) * L) ^ 45 * ((21 * (L - 1)) ^ 45 * 2 ^ L) ^ 2 :=
            le_trans h1 (𝒢                   _ hM90)
      _ = (441000 * (L - 1) ^ 3 * L) ^ 45 * 2 ^ (2 * L) := hmid
      _ ≤ (441000 * L ^ 4) ^ 45 * 2 ^ (2 * L) := by
            apply 𝒵                   
            apply 𝒦                  
            calc
              441000 * (L - 1) ^ 3 * L ≤ 441000 * L ^ 3 * L :=
                𝒵                    L (𝒢                   _ (𝒦                   hLsub 3))
              _ = 441000 * L ^ 4 := by ring
  have hcomb : 999 ^ 45 * 2 ^ (43 * L - 45) * 2 ^ (2 * L) ≤ (441000 * L ^ 4) ^ 45 * 2 ^ (2 * L) := by
    rw [hexp2, pow_add] at hLHS
    rw [mul_assoc]
    exact le_trans hLHS hRHS
  have hle := 𝒳                          hcomb (𝒸           (by decide))
  exact not_lt_of_ge hle (case_large_step L hL31)

/-- 中等区间通用排除引擎：利用 `σ` 上界、两步 `q' = n - p'` 自举与素数间隙上界导出矛盾 -/
private lemma interval_kill {n p q p' q' : ℕ}
    (hD1 : D n p q) (hD2 : D n p' q') (hlt : p < p')
    (hrel : 3 * (𝒜                 p' - 𝒜                 p) * 𝒜                 q' ≤
      𝒜                 p * (p' - p + 2))
    {ns ds pq1 p1_ub pq2 M2 G B_gap : ℕ}
    (hsig : ds * (∑ d ∈ n.divisors, d) ≤ ns * n)
    (_hpq1 : pq1 ≤ 𝒜                 q')
    (hp1 : ns * n < ds * pq1 * (𝒜                 p1_ub) → p' < p1_ub)
    (hstep1 : ns * n < ds * pq1 * 𝒜                 p1_ub)
    (hpq2 : p' < p1_ub → pq2 ≤ 𝒜                 q')
    (hM2 : ns * n < ds * pq2 * (M2 + 1))
    (hB_gap : M2 + 1 ≤ 𝒜                 B_gap)
    (hgap : ∀ a b, a.Prime → b.Prime → a < b → b ≤ B_gap →
      b - a ≤ G * (𝒜                 b - 𝒜                 a))
    (hfinal : (M2 - 1) * (G + 2) < 3 * pq2) : False := by
  have hp'lt : p' < p1_ub := hp1 hstep1
  have hpq2' : pq2 ≤ 𝒜                 q' := hpq2 hp'lt
  have hpip'_le : 𝒜                 p' ≤ M2 := by
    by_contra hbig
    have h1 : M2 + 1 ≤ 𝒜                 p' := by omega
    have hmul : ds * pq2 * (M2 + 1) ≤ ds * (𝒜                 p' * 𝒜                 q') := by
      calc
        ds * pq2 * (M2 + 1) = ds * ((M2 + 1) * pq2) := by ring
        _ ≤ ds * (𝒜                 p' * 𝒜                 q') :=
              𝒢                   ds (𝒲              h1 hpq2')
    rw [hD2.2.2.2.2] at hmul
    omega
  have hp'_le_B : p' ≤ B_gap := by
    by_contra hbig
    have hgt : B_gap < p' := by omega
    have h1 : 𝒜                 B_gap < 𝒜                 p' :=
      primeCounting_lt_of_lt_prime hD2.1 hgt
    omega
  have hgap_pp' : p' - p ≤ G * (𝒜                 p' - 𝒜                 p) :=
    hgap p p' hD1.1 hD2.1 hlt hp'_le_B
  have hk_pos : 1 ≤ 𝒜                 p' - 𝒜                 p := by
    have := primeCounting_lt_of_lt_prime hD2.1 hlt
    omega
  have hpip_le : 𝒜                 p ≤ M2 - 1 := by
    have := primeCounting_lt_of_lt_prime hD2.1 hlt
    omega
  have h3q : 3 * (𝒜                 p' - 𝒜                 p) * pq2 ≤
      (M2 - 1) * ((G + 2) * (𝒜                 p' - 𝒜                 p)) := by
    calc
      3 * (𝒜                 p' - 𝒜                 p) * pq2
          ≤ 3 * (𝒜                 p' - 𝒜                 p) * 𝒜                 q' :=
            𝒢                   _ hpq2'
      _ ≤ 𝒜                 p * (p' - p + 2) := hrel
      _ ≤ (M2 - 1) * (G * (𝒜                 p' - 𝒜                 p) + 2) :=
            𝒲              hpip_le (𝓐                    hgap_pp' 2)
      _ ≤ (M2 - 1) * ((G + 2) * (𝒜                 p' - 𝒜                 p)) := by
            apply 𝒢                  
            nlinarith
  have h3q' : 3 * pq2 * (𝒜                 p' - 𝒜                 p) ≤
      (M2 - 1) * (G + 2) * (𝒜                 p' - 𝒜                 p) := by
    linarith
  have hle := 𝒳                          h3q' (by omega)
  omega

/-- 纯 Chebyshev 上界版本的区间排除引擎（适用于 `n ≥ 150000`） -/
private lemma interval_kill_cheb {n p q p' q' : ℕ}
    (hD1 : D n p q) (hD2 : D n p' q') (hlt : p < p')
    (hrel : 3 * (𝒜                 p' - 𝒜                 p) * 𝒜                 q' ≤
      𝒜                 p * (p' - p + 2))
    {ns ds pq1 M1 L pq2 M2 : ℕ}
    (hsig : ds * (∑ d ∈ n.divisors, d) ≤ ns * n)
    (hpq1 : pq1 ≤ 𝒜                 q')
    (hM1 : ns * n < ds * pq1 * (M1 + 1))
    (hL : n < 2 ^ L)
    (hpq2 : p' ≤ L * (M1 + 1) + 1 → pq2 ≤ 𝒜                 q')
    (hM2 : ns * n < ds * pq2 * (M2 + 1))
    (hM2_le : M2 + 1 ≤ 797)
    (hfinal : (M2 - 1) * 36 < 3 * pq2) : False := by
  have hpip'_le1 : 𝒜                 p' ≤ M1 := by
    by_contra hbig
    have h1 : M1 + 1 ≤ 𝒜                 p' := by omega
    have hmul : ds * pq1 * (M1 + 1) ≤ ds * (𝒜                 p' * 𝒜                 q') := by
      calc
        ds * pq1 * (M1 + 1) = ds * ((M1 + 1) * pq1) := by ring
        _ ≤ ds * (𝒜                 p' * 𝒜                 q') :=
              𝒢                   ds (𝒲              h1 hpq1)
    rw [hD2.2.2.2.2] at hmul
    omega
  have hp'_le1 : p' ≤ L * (M1 + 1) + 1 := by
    have hp'odd : Odd p' := hD2.1.odd_of_ne_two (by
      have := hD1.1.two_le; omega)
    have hdiv : 2 * (p' / 2) = p' - 1 := by obtain ⟨t, ht⟩ := hp'odd; omega
    have hle : 2 * (p' / 2) + 1 ≤ 2 ^ L := by
      have : p' < n := by have := hD2.2.2.1; have := hD2.2.2.2.1; omega
      omega
    have h := chebyshev_nat (x := p') (L := L) hD2.1.two_le hle
    rw [hdiv] at h
    have hstep : L * (𝒜                 p' + 1) ≤ L * (M1 + 1) :=
      𝒢                   L (by omega)
    omega
  have hpq2' : pq2 ≤ 𝒜                 q' := hpq2 hp'_le1
  have hpip'_le2 : 𝒜                 p' ≤ M2 := by
    by_contra hbig
    have h1 : M2 + 1 ≤ 𝒜                 p' := by omega
    have hmul : ds * pq2 * (M2 + 1) ≤ ds * (𝒜                 p' * 𝒜                 q') := by
      calc
        ds * pq2 * (M2 + 1) = ds * ((M2 + 1) * pq2) := by ring
        _ ≤ ds * (𝒜                 p' * 𝒜                 q') :=
              𝒢                   ds (𝒲              h1 hpq2')
    rw [hD2.2.2.2.2] at hmul
    omega
  have hpi6113 : 𝒜                 6113 = 797 := pi_checkpoint (by decide)
  have hp'_le_B : p' ≤ 6113 := by
    by_contra hbig
    have hgt : 6113 < p' := by omega
    have h1 : 𝒜                 6113 < 𝒜                 p' :=
      primeCounting_lt_of_lt_prime hD2.1 hgt
    omega
  have hgap_pp' : p' - p ≤ 34 * (𝒜                 p' - 𝒜                 p) :=
    gap_bound_of_scan (G := 34) (B := 6113) (by decide) gap_34_ok p p' hD1.1 hD2.1 hlt hp'_le_B
  have hk_pos : 1 ≤ 𝒜                 p' - 𝒜                 p := by
    have := primeCounting_lt_of_lt_prime hD2.1 hlt
    omega
  have hpip_le : 𝒜                 p ≤ M2 - 1 := by
    have := primeCounting_lt_of_lt_prime hD2.1 hlt
    omega
  have h3q : 3 * pq2 * (𝒜                 p' - 𝒜                 p) ≤
      (M2 - 1) * 36 * (𝒜                 p' - 𝒜                 p) := by
    have h1 : 3 * (𝒜                 p' - 𝒜                 p) * pq2 ≤
        𝒜                 p * (34 * (𝒜                 p' - 𝒜                 p) + 2) := by
      calc
        3 * (𝒜                 p' - 𝒜                 p) * pq2
            ≤ 3 * (𝒜                 p' - 𝒜                 p) * 𝒜                 q' :=
              𝒢                   _ hpq2'
        _ ≤ 𝒜                 p * (p' - p + 2) := hrel
        _ ≤ 𝒜                 p * (34 * (𝒜                 p' - 𝒜                 p) + 2) :=
              𝒢                   _ (𝓐                    hgap_pp' 2)
    have h2 : 𝒜                 p * (34 * (𝒜                 p' - 𝒜                 p) + 2) ≤
        (M2 - 1) * (36 * (𝒜                 p' - 𝒜                 p)) := by
      apply 𝒲              hpip_le
      nlinarith
    linarith
  have hle := 𝒳                          h3q (by omega)
  omega

private lemma pi_ge_of_cheb {x L c : ℕ} (hx : 2 ≤ x) (hL : 2 * (x / 2) + 1 ≤ 2 ^ L)
    (hc : L * c < 2 * (x / 2)) : c ≤ 𝒜                 x := by
  have h := chebyshev_nat hx hL
  nlinarith

private lemma no_two_sols_strict {n p q p' q' : ℕ}
    (hD1 : D n p q) (hD2 : D n p' q') (hlt : p < p') : False := by
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have hq_odd_or_2 : q = 2 ∨ Odd q := hD1.2.1.eq_two_or_odd'
    rcases hq_odd_or_2 with rfl | hqodd
    · have := hD1.2.2.2.1; have := hD2.2.2.1; have := hD2.2.2.2.1; omega
    · have hp'odd : Odd p' := hD2.1.odd_of_ne_two (by omega)
      have hq'odd : Odd q' := hD2.2.1.odd_of_ne_two (by have := hD2.2.2.1; omega)
      obtain ⟨a, ha⟩ := hqodd
      obtain ⟨b, hb⟩ := hp'odd
      obtain ⟨c, hc⟩ := hq'odd
      have := hD1.2.2.2.1
      have := hD2.2.2.2.1
      omega
  have hp3 : 3 ≤ p := by have := hD1.1.two_le; omega
  have hp_odd : Odd p := hD1.1.odd_of_ne_two hp_ne2
  have hp'_odd : Odd p' := hD2.1.odd_of_ne_two (by omega)
  have hq'_odd : Odd q' := hD2.2.1.odd_of_ne_two (by have := hD2.2.2.1; omega)
  have hq_odd : Odd q := hD1.2.1.odd_of_ne_two (by have := hD1.2.2.1; omega)
  have heven_n : Even n := by
    obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd
    have := hD1.2.2.2.1
    exact ⟨a + b + 1, by omega⟩
  by_cases hn3000 : n < 3000
  · exact no_two_sols_lt_3000 hn3000 hD1 hD2 hp3 hlt heven_n
  -- 此时 n ≥ 3000，导出关键素数计数关系式
  have hq'_lt_q : q' < q := by
    have := hD1.2.2.2.1; have := hD2.2.2.2.1; omega
  have hq'_ge5 : 5 ≤ q' := by
    have := hD2.2.2.1; have := hD2.2.2.2.1; omega
  have hq_sub : q - q' = p' - p := by
    have := hD1.2.2.2.1; have := hD2.2.2.2.1; omega
  have heven_sub : Even (q - q') := by
    obtain ⟨a, ha⟩ := hq'_odd; obtain ⟨b, hb⟩ := hq_odd
    exact ⟨b - a, by omega⟩
  have hmod6 : 3 * (𝒜                 q - 𝒜                 q') ≤ p' - p + 2 := by
    simpa [hq_sub] using three_mul_primeCounting_sub_le hq'_ge5 (le_of_lt hq'_lt_q) heven_sub
  have hpip_le : 𝒜                 p ≤ 𝒜                 p' :=
    𝒞                          (le_of_lt hlt)
  have hpiq_le : 𝒜                 q' ≤ 𝒜                 q :=
    𝒞                          (le_of_lt hq'_lt_q)
  have hbal : (𝒜                 p' - 𝒜                 p) * 𝒜                 q' =
      𝒜                 p * (𝒜                 q - 𝒜                 q') := by
    have heq : 𝒜                 p * 𝒜                 q =
        𝒜                 p' * 𝒜                 q' := hD1.2.2.2.2.trans hD2.2.2.2.2.symm
    zify [hpip_le, hpiq_le] at heq ⊢
    linarith
  have hrel : 3 * (𝒜                 p' - 𝒜                 p) * 𝒜                 q' ≤
      𝒜                 p * (p' - p + 2) := by
    calc
      3 * (𝒜                 p' - 𝒜                 p) * 𝒜                 q'
          = 3 * ((𝒜                 p' - 𝒜                 p) * 𝒜                 q') := by ring
      _ = 𝒜                 p * (3 * (𝒜                 q - 𝒜                 q')) := by
            rw [hbal]; ring
      _ ≤ 𝒜                 p * (p' - p + 2) := 𝒢                   _ hmod6
  have hrel_simple : 3 * 𝒜                 q' ≤ 𝒜                 p * (p' - p + 2) := by
    have hk1 : 1 ≤ 𝒜                 p' - 𝒜                 p := by
      have := primeCounting_lt_of_lt_prime hD2.1 hlt; omega
    calc
      3 * 𝒜                 q' = 3 * 1 * 𝒜                 q' := by ring
      _ ≤ 3 * (𝒜                 p' - 𝒜                 p) * 𝒜                 q' :=
            𝒵                    _ (𝒢                   3 hk1)
      _ ≤ 𝒜                 p * (p' - p + 2) := hrel
  have hq'_half : n / 2 ≤ q' := by
    have := hD2.2.2.1; have := hD2.2.2.2.1; omega
  have hq'_sub : ∀ u, p' < u → n - u < q' := by
    intro u hu; have := hD2.2.2.2.1; omega
  have hp'_of_lt_pi : ∀ {ns ds pq1 u : ℕ},
      ds * (∑ d ∈ n.divisors, d) ≤ ns * n → pq1 ≤ 𝒜                 q' →
      ns * n < ds * pq1 * 𝒜                 u → p' < u := by
    intro ns ds pq1 u hsig hpq1 hlt_u
    by_contra hge
    have hpi_u : 𝒜                 u ≤ 𝒜                 p' :=
      𝒞                          (by omega)
    have hmul : ds * pq1 * 𝒜                 u ≤
        ds * (𝒜                 p' * 𝒜                 q') := by
      calc
        ds * pq1 * 𝒜                 u = ds * (𝒜                 u * pq1) := by ring
        _ ≤ ds * (𝒜                 p' * 𝒜                 q') :=
              𝒢                   ds (𝒲              hpi_u hpq1)
    rw [hD2.2.2.2.2] at hmul
    omega
  -- 按区间逐段排除
  by_cases hn_big : 2 ^ 30 ≤ n
  · exact no_two_sols_ge_2pow30 hn_big hD1 hD2 hp3 hlt hrel_simple
  by_cases h1 : n < 5000
  · have hsig := sigma_le_30030 (n := n) (by omega) (by omega)
    have hpq1 : 239 ≤ 𝒜                 q' :=
      (pi_checkpoint (x := 1500) (v := 239) (by decide)) ▸ 𝒞                          (by omega)
    exact interval_kill hD1 hD2 hlt hrel (ns := 77) (ds := 16) (pq1 := 239) (p1_ub := 547)
      (pq2 := 363) (M2 := 66) (G := 14) (B_gap := 379) hsig hpq1 (hp'_of_lt_pi hsig hpq1)
      (by rw [pi_checkpoint (x := 547) (v := 101) (by decide)]; omega)
      (fun hu => (pi_checkpoint (x := 2454) (v := 363) (by decide)) ▸
        𝒞                          (by have := hq'_sub 547 hu; omega))
      (by omega) (by rw [pi_checkpoint (x := 379) (v := 75) (by decide)]; decide)
      (gap_bound_of_scan (by decide) gap_14_ok) (by decide)
  by_cases h2 : n < 9000
  · have hsig := sigma_le_30030 (n := n) (by omega) (by omega)
    have hpq1 : 367 ≤ 𝒜                 q' :=
      (pi_checkpoint (x := 2500) (v := 367) (by decide)) ▸ 𝒞                          (by omega)
    exact interval_kill hD1 hD2 hlt hrel (ns := 77) (ds := 16) (pq1 := 367) (p1_ub := 653)
      (pq2 := 593) (M2 := 73) (G := 14) (B_gap := 379) hsig hpq1 (hp'_of_lt_pi hsig hpq1)
      (by rw [pi_checkpoint (x := 653) (v := 119) (by decide)]; omega)
      (fun hu => (pi_checkpoint (x := 4348) (v := 593) (by decide)) ▸
        𝒞                          (by have := hq'_sub 653 hu; omega))
      (by omega) (by rw [pi_checkpoint (x := 379) (v := 75) (by decide)]; decide)
      (gap_bound_of_scan (by decide) gap_14_ok) (by decide)
  by_cases h3 : n < 16000
  · have hsig := sigma_le_30030 (n := n) (by omega) (by omega)
    have hpq1 : 610 ≤ 𝒜                 q' :=
      (pi_checkpoint (x := 4500) (v := 610) (by decide)) ▸ 𝒞                          (by omega)
    exact interval_kill hD1 hD2 hlt hrel (ns := 77) (ds := 16) (pq1 := 610) (p1_ub := 709)
      (pq2 := 1040) (M2 := 74) (G := 14) (B_gap := 379) hsig hpq1 (hp'_of_lt_pi hsig hpq1)
      (by rw [pi_checkpoint (x := 709) (v := 127) (by decide)]; omega)
      (fun hu => (pi_checkpoint (x := 8292) (v := 1040) (by decide)) ▸
        𝒞                          (by have := hq'_sub 709 hu; omega))
      (by omega) (by rw [pi_checkpoint (x := 379) (v := 75) (by decide)])
      (gap_bound_of_scan (by decide) gap_14_ok) (by decide)
  by_cases h4 : n < 30030
  · have hsig := sigma_le_30030 (n := n) (by omega) (by omega)
    have hpq1 : 1007 ≤ 𝒜                 q' :=
      (pi_checkpoint (x := 8000) (v := 1007) (by decide)) ▸ 𝒞                          (by omega)
    exact interval_kill hD1 hD2 hlt hrel (ns := 77) (ds := 16) (pq1 := 1007) (p1_ub := 827)
      (pq2 := 1083) (M2 := 133) (G := 18) (B_gap := 757) hsig hpq1 (hp'_of_lt_pi hsig hpq1)
      (by rw [pi_checkpoint (x := 827) (v := 144) (by decide)]; omega)
      (fun hu => le_trans (pi_ge_of_cheb (x := 15174) (L := 14) (c := 1083) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hq'_sub 827 hu; omega)))
      (by omega) (by rw [pi_checkpoint (x := 757) (v := 134) (by decide)])
      (gap_bound_of_scan (by decide) gap_18_ok) (by decide)
  by_cases h5 : n < 60000
  · have hsig := sigma_le_510510 (n := n) (by omega) (by omega)
    have hpq1 : 1072 ≤ 𝒜                 q' :=
      le_trans (pi_ge_of_cheb (x := 15015) (L := 14) (c := 1072) (by decide) (by decide) (by decide))
        (𝒞                          (by omega))
    exact interval_kill hD1 hD2 hlt hrel (ns := 1001) (ds := 192) (pq1 := 1072) (p1_ub := 1907)
      (pq2 := 1874) (M2 := 166) (G := 20) (B_gap := 991) hsig hpq1 (hp'_of_lt_pi hsig hpq1)
      (by rw [pi_checkpoint (x := 1907) (v := 292) (by decide)]; omega)
      (fun hu => le_trans (pi_ge_of_cheb (x := 28124) (L := 15) (c := 1874) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hq'_sub 1907 hu; omega)))
      (by omega) (by rw [pi_checkpoint (x := 991) (v := 167) (by decide)])
      (gap_bound_of_scan (by decide) gap_20_ok) (by decide)
  by_cases h6 : n < 150000
  · have hsig := sigma_le_510510 (n := n) (by omega) (by omega)
    have hpq1 : 1999 ≤ 𝒜                 q' :=
      le_trans (pi_ge_of_cheb (x := 30000) (L := 15) (c := 1999) (by decide) (by decide) (by decide))
        (𝒞                          (by omega))
    exact interval_kill hD1 hD2 hlt hrel (ns := 1001) (ds := 192) (pq1 := 1999) (p1_ub := 2693)
      (pq2 := 3581) (M2 := 218) (G := 34) (B_gap := 6113) hsig hpq1 (hp'_of_lt_pi hsig hpq1)
      (by rw [pi_checkpoint (x := 2693) (v := 392) (by decide)]; omega)
      (fun hu => le_trans (pi_ge_of_cheb (x := 57308) (L := 16) (c := 3581) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hq'_sub 2693 hu; omega)))
      (by omega) (by rw [pi_checkpoint (x := 6113) (v := 797) (by decide)]; decide)
      (gap_bound_of_scan (by decide) gap_34_ok) (by decide)
  by_cases h7 : n < 510510
  · have hsig := sigma_le_510510 (n := n) (by omega) (by omega)
    have hpq1 : 4411 ≤ 𝒜                 q' :=
      le_trans (pi_ge_of_cheb (x := 75000) (L := 17) (c := 4411) (by decide) (by decide) (by decide))
        (𝒞                          (by omega))
    exact interval_kill_cheb hD1 hD2 hlt hrel (ns := 1001) (ds := 192) (pq1 := 4411) (M1 := 603)
      (L := 19) (pq2 := 7695) (M2 := 345) hsig hpq1 (by omega) (by norm_num; omega)
      (fun hu => le_trans (pi_ge_of_cheb (x := 138523) (L := 18) (c := 7695) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hD2.2.2.2.1; omega)))
      (by omega) (by decide) (by decide)
  by_cases h8 : n < 2000000
  · have hsig := sigma_le_2pow30 (by omega) (not_le.mp hn_big)
    have hpq1 : 14180 ≤ 𝒜                 q' :=
      le_trans (pi_ge_of_cheb (x := 255255) (L := 18) (c := 14180) (by decide) (by decide) (by decide))
        (𝒞                          (by omega))
    exact interval_kill_cheb hD1 hD2 hlt hrel (ns := 612) (ds := 100) (pq1 := 14180) (M1 := 863)
      (L := 21) (pq2 := 25913) (M2 := 472) hsig hpq1 (by omega) (by norm_num; omega)
      (fun hu => le_trans (pi_ge_of_cheb (x := 492365) (L := 19) (c := 25913) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hD2.2.2.2.1; omega)))
      (by omega) (by decide) (by decide)
  by_cases h9 : n < 10000000
  · have hsig := sigma_le_2pow30 (by omega) (not_le.mp hn_big)
    have hpq1 : 49999 ≤ 𝒜                 q' :=
      le_trans (pi_ge_of_cheb (x := 1000000) (L := 20) (c := 49999) (by decide) (by decide) (by decide))
        (𝒞                          (by omega))
    exact interval_kill_cheb hD1 hD2 hlt hrel (ns := 612) (ds := 100) (pq1 := 49999) (M1 := 1224)
      (L := 24) (pq2 := 93837) (M2 := 652) hsig hpq1 (by omega) (by norm_num; omega)
      (fun hu => le_trans (pi_ge_of_cheb (x := 1970599) (L := 21) (c := 93837) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hD2.2.2.2.1; omega)))
      (by omega) (by decide) (by decide)
  by_cases h10 : n < 50000000
  · have hsig := sigma_le_2pow30 (by omega) (not_le.mp hn_big)
    have hpq1 : 217391 ≤ 𝒜                 q' :=
      le_trans (pi_ge_of_cheb (x := 5000000) (L := 23) (c := 217391) (by decide) (by decide) (by decide))
        (𝒞                          (by omega))
    exact interval_kill_cheb hD1 hD2 hlt hrel (ns := 612) (ds := 100) (pq1 := 217391) (M1 := 1407)
      (L := 26) (pq2 := 415141) (M2 := 737) hsig hpq1 (by omega) (by norm_num; omega)
      (fun hu => le_trans (pi_ge_of_cheb (x := 9963391) (L := 24) (c := 415141) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hD2.2.2.2.1; omega)))
      (by omega) (by decide) (by decide)
  by_cases h11 : n < 250000000
  · have hsig := sigma_le_2pow30 (by omega) (not_le.mp hn_big)
    have hpq1 : 999999 ≤ 𝒜                 q' :=
      le_trans (pi_ge_of_cheb (x := 25000000) (L := 25) (c := 999999) (by decide) (by decide) (by decide))
        (𝒞                          (by omega))
    exact interval_kill_cheb hD1 hD2 hlt hrel (ns := 612) (ds := 100) (pq1 := 999999) (M1 := 1530)
      (L := 28) (pq2 := 1921428) (M2 := 796) hsig hpq1 (by omega) (by norm_num; omega)
      (fun hu => le_trans (pi_ge_of_cheb (x := 49957131) (L := 26) (c := 1921428) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hD2.2.2.2.1; omega)))
      (by omega) (by decide) (by decide)
  · have hsig := sigma_le_2pow30 (by omega) (not_le.mp hn_big)
    have hpq1 : 4629629 ≤ 𝒜                 q' :=
      le_trans (pi_ge_of_cheb (x := 125000000) (L := 27) (c := 4629629) (by decide) (by decide) (by decide))
        (𝒞                          (by omega))
    exact interval_kill_cheb hD1 hD2 hlt hrel (ns := 612) (ds := 100) (pq1 := 4629629) (M1 := 1419)
      (L := 30) (pq2 := 8927049) (M2 := 736) hsig hpq1 (by omega) (not_le.mp hn_big)
      (fun hu => le_trans (pi_ge_of_cheb (x := 249957399) (L := 28) (c := 8927049) (by decide) (by decide) (by decide))
        (𝒞                          (by have := hD2.2.2.2.1; omega)))
      (by omega) (by decide) (by decide)

end OMA.P_oeis_a273286_R1_H2

open OMA.P_oeis_a273286_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a273286_R1.H2 := by
  intro n p q p' q' hD1 hD2
  rcases lt_trichotomy p p' with hlt | heq | hgt
  · exact False.elim (no_two_sols_strict hD1 hD2 hlt)
  · subst heq
    have h1 := hD1.2.2.2.1
    have h2 := hD2.2.2.2.1
    exact ⟨rfl, by omega⟩
  · exact False.elim (no_two_sols_strict hD2 hD1 hgt)
