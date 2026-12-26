import OMAReductions.R_erdos_796_R1_H3_R1
open Finset renaming Icc → 𝒞,mem_Icc → 𝒢,mem_filter → 𝒦,sum_congr → 𝒯,range → 𝒲,sum_add_distrib → 𝒳,mem_range → 𝒷,mem_product → 𝒸,sum_le_sum → 𝒻,sum_insert → 𝒽,mem_insert → 𝒾,abs_sum_le_sum_abs → 𝓂,card_eq_sum_ones → 𝓃,sum_filter → 𝓅,sum_fiberwise_of_maps_to → 𝓆,sum_bij → 𝓈,mem_Ioc → 𝓉,sum_const → 𝓊,mul_sum → 𝓎,Ioc → 𝓏,sum_sub_distrib → 𝓖,card_filter_le → 𝓘,sum_eq_zero → 𝓜,card_bij → 𝓠,sum_div → 𝓧,mem_union → 𝓨,mem_singleton → 𝓩,filter_singleton → 𝓪,disjoint_left → 𝓫,card_union_of_disjoint → 𝓬
open Nat renaming sqrt → 𝒥,primeCounting → 𝒩,Prime → 𝒪,le_div_iff_mul_le → 𝒴,le_sqrt → 𝒵,sub_le → 𝒿,sqrt_le → 𝓀,monotone_primeCounting → 𝓁,lt_succ_sqrt → 𝓌,cast_nonneg → 𝓍,sqrt_le_sqrt → 𝓒,sqrt_le_self → 𝓓,mul_le_mul → 𝓔,cast_sub → 𝓚,lt_of_not_le → 𝓣,card_Icc → 𝓦
open Real renaming log → 𝒜,sqrt → 𝒬,log_le_sub_one_of_pos → 𝒰,log_le_log → 𝒱,log_div → 𝒶,log_pow → 𝒹,norm_of_nonneg → 𝓇,norm_eq_abs → 𝓋,sqrt_pos → 𝓐,sq_sqrt → 𝓑,tendsto_sqrt_atTop → 𝓗,log_pos → 𝓙,continuousAt_log → 𝓛,log_nonneg → 𝓢,le_sqrt → 𝓥,tendsto_log_atTop → 𝓭,mul_self_sqrt → 𝓮,lt_log_iff_exp_lt → 𝓯,log_one → 𝓰,log_mul → 𝓱,log_inv → 𝓲,exp_one_lt_d9 → 𝓳


-- Step erdos-796.R1.H3.R1.H1: hypothesis H1 of reduction erdos-796.R1.H3_R1
-- Credit: @erubboli

namespace OMA.Erdos796R1H3R1H1

open Filter Finset
open scoped Topology

private def Nj (n j : ℕ) : ℕ :=
  ((𝒞          1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card

private def Bfun (n : ℕ) : ℕ :=
  ∑ j ∈ 𝒞          1 n, Nj n j * (1 + 𝒩                 j)

private def piR (k : ℕ) : ℝ := (𝒩                 k : ℝ)

private noncomputable def Sinv (N : ℕ) : ℝ :=
  ∑ p ∈ (𝒞          1 N).filter 𝒪        , (1 : ℝ) / (p : ℝ)

private lemma piR_nonneg (k : ℕ) : 0 ≤ piR k := 𝓍               _

/-! ### Part 1: Combinatorial identities for `Nat.primeCounting` and `Bfun` -/

private lemma primeCounting_eq_card_Icc (n : ℕ) :
    𝒩                 n = ((𝒞          1 n).filter 𝒪        ).card := by
  rw [𝒩                , Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [𝒦                , 𝒷               , 𝒢             ]
  constructor
  · rintro ⟨hp, hpr⟩
    exact ⟨⟨hpr.one_lt.le, Nat.lt_succ_iff.mp hp⟩, hpr⟩
  · rintro ⟨⟨_, hp⟩, hpr⟩
    exact ⟨Nat.lt_succ_of_le hp, hpr⟩

private lemma primeCounting_sub_eq_card_Ioc {a b : ℕ} (hab : a ≤ b) :
    𝒩                 b - 𝒩                 a = ((𝓏          a b).filter 𝒪        ).card := by
  rw [primeCounting_eq_card_Icc b, primeCounting_eq_card_Icc a]
  have hdisj : Disjoint ((𝒞          1 a).filter 𝒪        ) ((𝓏          a b).filter 𝒪        ) := by
    rw [𝓫                   ]
    intro x hx1 hx2
    simp only [𝒦                , 𝒢             , 𝓉             ] at hx1 hx2
    omega
  have hunion :
      (𝒞          1 b).filter 𝒪         =
        (𝒞          1 a).filter 𝒪         ∪ (𝓏          a b).filter 𝒪         := by
    ext p
    simp only [𝓨               , 𝒦                , 𝒢             , 𝓉             ]
    constructor
    · rintro ⟨⟨h1, hb⟩, hp⟩
      by_cases ha : p ≤ a
      · exact Or.inl ⟨⟨h1, ha⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
    · rintro (⟨⟨h1, ha⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
      · exact ⟨⟨h1, ha.trans hab⟩, hp⟩
      · exact ⟨⟨hp.one_lt.le, hb⟩, hp⟩
  rw [hunion, 𝓬                             hdisj]
  omega

private lemma piR_diff (k : ℕ) (hk : 1 ≤ k) :
    piR k - piR (k - 1) = if k.Prime then (1 : ℝ) else 0 := by
  unfold piR
  have hle : 𝒩                 (k - 1) ≤ 𝒩                 k :=
    𝓁                          (𝒿          k 1)
  have hsub : (𝒩                 k : ℝ) - (𝒩                 (k - 1) : ℝ) =
      ((𝒩                 k - 𝒩                 (k - 1) : ℕ) : ℝ) := by
    rw [𝓚            hle]
  rw [hsub, primeCounting_sub_eq_card_Ioc (𝒿          k 1)]
  have hIoc : 𝓏          (k - 1) k = {k} := by
    ext x
    simp only [𝓉             , 𝓩                   ]
    omega
  rw [hIoc, 𝓪                      ]
  split_ifs <;> simp

private lemma sum_by_parts (f : ℕ → ℝ) (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ 𝒞          3 N, (piR k - piR (k - 1)) * f k =
      piR N * f N - piR 2 * f 3 +
        ∑ k ∈ 𝒞          3 (N - 1), piR k * (f k - f (k + 1)) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hN with h3 | hgt
    · have hm : m = 2 := by omega
      subst hm
      simp
      ring
    · have hm3 : 3 ≤ m := by omega
      have hsub : m + 1 - 1 = m := by omega
      have hsplit1 : 𝒞          3 (m + 1) = insert (m + 1) (𝒞          3 m) := by
        ext x; simp only [𝒢             , 𝒾                ]; omega
      have hnot1 : m + 1 ∉ 𝒞          3 m := by simp
      have hsplit2 : 𝒞          3 m = insert m (𝒞          3 (m - 1)) := by
        ext x; simp only [𝒢             , 𝒾                ]; omega
      have hnot2 : m ∉ 𝒞          3 (m - 1) := by simp; omega
      rw [hsplit1, 𝒽                 hnot1, ih hm3, hsub, hsplit2, 𝒽                 hnot2]
      ring

private lemma sum_primes_eq_sum_diff (f : ℕ → ℝ) (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (𝒞          1 N).filter 𝒪        , f p =
      f 2 + ∑ k ∈ 𝒞          3 N, (piR k - piR (k - 1)) * f k := by
  have h1 : ∑ k ∈ 𝒞          3 N, (piR k - piR (k - 1)) * f k =
      ∑ p ∈ (𝒞          3 N).filter 𝒪        , f p := by
    rw [𝓅                ]
    refine 𝒯                rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by simp only [𝒢             ] at hk; omega
    rw [piR_diff k hk1]
    split_ifs <;> ring
  rw [h1]
  have hset : (𝒞          1 N).filter 𝒪         = insert 2 ((𝒞          3 N).filter 𝒪        ) := by
    ext p
    simp only [𝒦                , 𝒢             , 𝒾                ]
    constructor
    · rintro ⟨⟨h1, hN'⟩, hp⟩
      rcases eq_or_lt_of_le hp.two_le with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hgt, hN'⟩, hp⟩
    · rintro (rfl | ⟨⟨h3, hN'⟩, hp⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hN'⟩, hp⟩
  have hnot : (2 : ℕ) ∉ (𝒞          3 N).filter 𝒪         := by simp
  rw [hset, 𝒽                 hnot]

private lemma Bfun_exact (n : ℕ) (hn : 4 ≤ n) :
    (Bfun n : ℝ) = (piR n - piR (𝒥        n)) +
      ∑ p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        ,
        (piR (n / p) - piR (𝒥        n)) := by
  set s := 𝒥        n with hs_def
  set m := 𝒥        (n - 1) with hm_def
  set Q := (𝒞          1 n).filter (fun q => q.Prime ∧ n < q * q) with hQ_def
  set P := (𝒞          1 m).filter 𝒪         with hP_def
  have hB1 : Bfun n = ∑ q ∈ Q, (1 + 𝒩                 (n / q)) := by
    unfold Bfun Nj
    have hmap : ∀ q ∈ Q, n / q ∈ 𝒞          1 n := by
      intro q hq
      simp only [hQ_def, 𝒦                , 𝒢             ] at hq
      simp only [𝒢             ]
      exact ⟨Nat.div_pos hq.1.2 (by omega), Nat.div_le_self n q⟩
    rw [← 𝓆                               hmap]
    refine 𝒯                rfl fun j _ => ?_
    have hfilt : Q.filter (fun q => n / q = j) =
        (𝒞          1 n).filter (fun q => q.Prime ∧ n < q * q ∧ n / q = j) := by
      ext q
      simp only [hQ_def, 𝒦                ]
      tauto
    have hcongr : ∑ q ∈ Q.filter (fun q => n / q = j), (1 + 𝒩                 (n / q)) =
        ∑ _q ∈ Q.filter (fun q => n / q = j), (1 + 𝒩                 j) :=
      𝒯                rfl fun q hq => by rw [(𝒦.mp                 hq).2]
    rw [hcongr, 𝓊               , smul_eq_mul, hfilt]
  have hQ_eq : Q = (𝓏          s n).filter 𝒪         := by
    ext q
    simp only [hQ_def, 𝒦                , 𝒢             , 𝓉             ]
    constructor
    · rintro ⟨⟨_, hqn⟩, hqp, hqq⟩
      have hsq : s < q := by
        by_contra hle
        have hle' : q ≤ s := Nat.le_of_not_lt hle
        have h1 : q * q ≤ s * s := Nat.mul_self_le_mul_self hle'
        have h2 : s * s ≤ n := by rw [hs_def]; exact 𝓀           n
        omega
      exact ⟨⟨hsq, hqn⟩, hqp⟩
    · rintro ⟨⟨hsq, hqn⟩, hqp⟩
      have hqq : n < q * q := by
        have hlt : n < (s + 1) * (s + 1) := by rw [hs_def]; exact 𝓌                n
        have hle : s + 1 ≤ q := hsq
        nlinarith
      exact ⟨⟨hqp.one_lt.le, hqn⟩, hqp, hqq⟩
  have hQ_card : (Q.card : ℝ) = piR n - piR s := by
    rw [hQ_eq, ← primeCounting_sub_eq_card_Ioc (𝓓                n)]
    unfold piR
    rw [𝓚            (𝓁                          (𝓓                n))]
  have hswap : ∑ q ∈ Q, 𝒩                 (n / q) =
      ∑ p ∈ P, (𝒩                 (n / p) - 𝒩                 s) := by
    set S := (P ×ˢ Q).filter (fun pq => pq.1 * pq.2 ≤ n)
    have hleft : S.card = ∑ q ∈ Q, 𝒩                 (n / q) := by
      have h1 : S.card = ∑ q ∈ Q, (P.filter (fun p => p * q ≤ n)).card := by
        have hmaps : ∀ pq ∈ S, pq.2 ∈ Q := by
          intro pq hpq
          exact (𝒸.mp                  (𝒦.mp                 hpq).1).2
        rw [𝓃                      , ← 𝓆                               hmaps]
        refine 𝒯                rfl fun q hq => ?_
        rw [← 𝓃                      ]
        refine 𝓠               (fun pq _ => pq.1) ?_ ?_ ?_
        · intro pq hpq
          simp only [S, 𝒦                , 𝒸                 ] at hpq
          exact 𝒦.mpr                 ⟨hpq.1.1.1, hpq.2 ▸ hpq.1.2⟩
        · intro a ha b hb hab
          simp only [𝒦                ] at ha hb
          exact Prod.ext hab (ha.2.trans hb.2.symm)
        · intro p hp
          simp only [𝒦                ] at hp
          refine ⟨(p, q), ?_, rfl⟩
          simp only [S, 𝒦                , 𝒸                 ]
          exact ⟨⟨⟨hp.1, hq⟩, hp.2⟩, trivial⟩
      rw [h1]
      refine 𝒯                rfl fun q hq => ?_
      rw [primeCounting_eq_card_Icc]
      congr 1
      ext p
      simp only [hP_def, hQ_def, 𝒦                , 𝒢             ] at hq ⊢
      constructor
      · rintro ⟨⟨⟨h1, _⟩, hp⟩, hpq⟩
        exact ⟨⟨h1, (𝒴                     (by omega)).mpr hpq⟩, hp⟩
      · rintro ⟨⟨h1, hpd⟩, hp⟩
        have hpq : p * q ≤ n := (𝒴                     (by omega)).mp hpd
        have hlt : p < q := by nlinarith
        have hpp_lt : p * p < n := by nlinarith
        have hpp : p * p ≤ n - 1 := by omega
        have hpm : p ≤ m := 𝒵.mpr           hpp
        exact ⟨⟨⟨h1, hpm⟩, hp⟩, hpq⟩
    have hright : S.card = ∑ p ∈ P, (𝒩                 (n / p) - 𝒩                 s) := by
      have h1 : S.card = ∑ p ∈ P, (Q.filter (fun q => p * q ≤ n)).card := by
        have hmaps : ∀ pq ∈ S, pq.1 ∈ P := by
          intro pq hpq
          exact (𝒸.mp                  (𝒦.mp                 hpq).1).1
        rw [𝓃                      , ← 𝓆                               hmaps]
        refine 𝒯                rfl fun p hp => ?_
        rw [← 𝓃                      ]
        refine 𝓠               (fun pq _ => pq.2) ?_ ?_ ?_
        · intro pq hpq
          simp only [S, 𝒦                , 𝒸                 ] at hpq
          exact 𝒦.mpr                 ⟨hpq.1.1.2, hpq.2 ▸ hpq.1.2⟩
        · intro a ha b hb hab
          simp only [𝒦                ] at ha hb
          exact Prod.ext (ha.2.trans hb.2.symm) hab
        · intro q hq
          simp only [𝒦                ] at hq
          refine ⟨(p, q), ?_, rfl⟩
          simp only [S, 𝒦                , 𝒸                 ]
          exact ⟨⟨⟨hp, hq.1⟩, hq.2⟩, trivial⟩
      rw [h1]
      refine 𝒯                rfl fun p hp => ?_
      have hp_mem : 1 ≤ p ∧ p ≤ m ∧ p.Prime := by
        simp only [hP_def, 𝒦                , 𝒢             ] at hp
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      have hs_le_div : s ≤ n / p := by
        rw [𝒴                     (by omega)]
        have hps : p ≤ s := hp_mem.2.1.trans (𝓒                (𝒿          n 1))
        have hss : s * s ≤ n := by rw [hs_def]; exact 𝓀           n
        nlinarith
      rw [primeCounting_sub_eq_card_Ioc hs_le_div]
      congr 1
      ext q
      simp only [hQ_eq, 𝒦                , 𝓉             ]
      constructor
      · rintro ⟨⟨⟨hsq, _⟩, hqp⟩, hpq⟩
        exact ⟨⟨hsq, (𝒴                     (by omega)).mpr (by linarith [mul_comm p q])⟩, hqp⟩
      · rintro ⟨⟨hsq, hqd⟩, hqp⟩
        have hqp_le : q * p ≤ n := (𝒴                     (by omega)).mp hqd
        have hqn : q ≤ n := by nlinarith [hp_mem.1]
        exact ⟨⟨⟨hsq, hqn⟩, hqp⟩, by linarith [mul_comm p q]⟩
    omega
  rw [hB1, 𝒳                     , 𝓊               , smul_eq_mul, mul_one, hswap]
  push_cast
  rw [hQ_card]
  congr 1
  refine 𝒯                rfl fun p hp => ?_
  have hp_mem : 1 ≤ p ∧ p ≤ m ∧ p.Prime := by
    simp only [hP_def, 𝒦                , 𝒢             ] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hs_le_div : s ≤ n / p := by
    rw [𝒴                     (by omega)]
    have hps : p ≤ s := hp_mem.2.1.trans (𝓒                (𝒿          n 1))
    have hss : s * s ≤ n := by rw [hs_def]; exact 𝓀           n
    nlinarith
  unfold piR
  rw [𝓚            (𝓁                          hs_le_div)]

/-! ### Part 2: Elementary logarithm and telescoping bounds -/

private lemma one_lt_log_three : (1 : ℝ) < 𝒜        3 := by
  rw [𝓯                      (by norm_num)]
  linarith [𝓳                 ]

private lemma one_lt_log_nat {k : ℕ} (hk : 3 ≤ k) : (1 : ℝ) < 𝒜        (k : ℝ) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact one_lt_log_three.trans_le (𝒱               (by norm_num) hk3)

private lemma log_two_pos : (0 : ℝ) < 𝒜        2 :=
  𝓙            (by norm_num)

private lemma log_succ_sub_log_le {k : ℕ} (hk : 1 ≤ k) :
    𝒜        ((k : ℝ) + 1) - 𝒜        (k : ℝ) ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← 𝒶            (by positivity) hk0.ne']
  have h1 := 𝒰                          (show 0 < ((k : ℝ) + 1) / k by positivity)
  have h2 : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

private lemma one_div_succ_le_log_succ_sub_log {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ 𝒜        ((k : ℝ) + 1) - 𝒜        (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := 𝒰                          (show 0 < (k : ℝ) / ((k : ℝ) + 1) by positivity)
  rw [𝒶            hk0.ne' hk1.ne'] at h1
  have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
  linarith

private lemma log_one_add_le {u : ℝ} (hu : 0 < u) : 𝒜        (1 + u) ≤ u := by
  linarith [𝒰                          (show 0 < 1 + u by linarith)]

private lemma div_one_add_le_log_one_add {u : ℝ} (hu : 0 < u) :
    u / (1 + u) ≤ 𝒜        (1 + u) := by
  have h1 := 𝒰                          (show 0 < 1 / (1 + u) by positivity)
  rw [𝒶            one_ne_zero (by positivity), 𝓰           , zero_sub] at h1
  have h2 : 1 / (1 + u) - 1 = -(u / (1 + u)) := by field_simp; ring
  linarith

private lemma abs_inv_mul_log_sub_loglog_diff {k : ℕ} (hk : 3 ≤ k) :
    |1 / (((k : ℝ) + 1) * 𝒜        (k : ℝ)) -
        (𝒜        (𝒜        ((k : ℝ) + 1)) - 𝒜        (𝒜        (k : ℝ)))| ≤
      1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlk : (1 : ℝ) < 𝒜        (k : ℝ) := one_lt_log_nat hk
  have hlk0 : (0 : ℝ) < 𝒜        (k : ℝ) := by linarith
  have hd_lo : 1 / ((k : ℝ) + 1) ≤ 𝒜        ((k : ℝ) + 1) - 𝒜        (k : ℝ) :=
    one_div_succ_le_log_succ_sub_log (by omega)
  have hd_hi : 𝒜        ((k : ℝ) + 1) - 𝒜        (k : ℝ) ≤ 1 / (k : ℝ) :=
    log_succ_sub_log_le (by omega)
  set δ := 𝒜        ((k : ℝ) + 1) - 𝒜        (k : ℝ) with hδ
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hd_lo
  have hll : 𝒜        (𝒜        ((k : ℝ) + 1)) - 𝒜        (𝒜        (k : ℝ)) =
      𝒜        (1 + δ / 𝒜        (k : ℝ)) := by
    have hlk1 : 0 < 𝒜        ((k : ℝ) + 1) := by linarith
    rw [← 𝒶            hlk1.ne' hlk0.ne']
    congr 1
    field_simp [hδ]
    ring
  rw [hll]
  have hu0 : 0 < δ / 𝒜        (k : ℝ) := by positivity
  have hup : 𝒜        (1 + δ / 𝒜        (k : ℝ)) ≤ 1 / ((k : ℝ) * 𝒜        (k : ℝ)) := by
    calc 𝒜        (1 + δ / 𝒜        (k : ℝ))
        ≤ δ / 𝒜        (k : ℝ) := log_one_add_le hu0
      _ ≤ (1 / (k : ℝ)) / 𝒜        (k : ℝ) := div_le_div_of_nonneg_right hd_hi hlk0.le
      _ = 1 / ((k : ℝ) * 𝒜        (k : ℝ)) := by rw [div_div]
  have hlo : 1 / (((k : ℝ) + 1) * (𝒜        (k : ℝ) + 1 / (k : ℝ))) ≤
      𝒜        (1 + δ / 𝒜        (k : ℝ)) := by
    have hfrac : (δ / 𝒜        (k : ℝ)) / (1 + δ / 𝒜        (k : ℝ)) =
        δ / (𝒜        (k : ℝ) + δ) := by
      field_simp
    calc 1 / (((k : ℝ) + 1) * (𝒜        (k : ℝ) + 1 / (k : ℝ)))
        = (1 / ((k : ℝ) + 1)) / (𝒜        (k : ℝ) + 1 / (k : ℝ)) := by rw [div_div]
      _ ≤ δ / (𝒜        (k : ℝ) + 1 / (k : ℝ)) :=
          div_le_div_of_nonneg_right hd_lo (by positivity)
      _ ≤ δ / (𝒜        (k : ℝ) + δ) :=
          div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
      _ = (δ / 𝒜        (k : ℝ)) / (1 + δ / 𝒜        (k : ℝ)) := hfrac.symm
      _ ≤ 𝒜        (1 + δ / 𝒜        (k : ℝ)) := div_one_add_le_log_one_add hu0
  rw [abs_le]
  constructor
  · have hdiff : 1 / ((k : ℝ) * 𝒜        (k : ℝ)) - 1 / (((k : ℝ) + 1) * 𝒜        (k : ℝ)) =
        1 / ((k : ℝ) * ((k : ℝ) + 1) * 𝒜        (k : ℝ)) := by
      field_simp; ring
    have hle1 : 1 / ((k : ℝ) * ((k : ℝ) + 1) * 𝒜        (k : ℝ)) ≤
        1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact le_mul_of_one_le_right (by positivity) hlk.le
    linarith
  · have hdiff : 1 / (((k : ℝ) + 1) * 𝒜        (k : ℝ)) -
        1 / (((k : ℝ) + 1) * (𝒜        (k : ℝ) + 1 / (k : ℝ))) =
        1 / ((k : ℝ) * ((k : ℝ) + 1) * 𝒜        (k : ℝ) * (𝒜        (k : ℝ) + 1 / (k : ℝ))) := by
      field_simp; ring
    have hle1 : 1 / ((k : ℝ) * ((k : ℝ) + 1) * 𝒜        (k : ℝ) *
        (𝒜        (k : ℝ) + 1 / (k : ℝ))) ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have hprod : 1 ≤ 𝒜        (k : ℝ) * (𝒜        (k : ℝ) + 1 / (k : ℝ)) := by
        nlinarith [show (0 : ℝ) < 1 / k by positivity]
      have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
      calc (k : ℝ) * ((k : ℝ) + 1)
          = (k : ℝ) * ((k : ℝ) + 1) * 1 := by ring
        _ ≤ (k : ℝ) * ((k : ℝ) + 1) * (𝒜        (k : ℝ) * (𝒜        (k : ℝ) + 1 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod hkk
        _ = (k : ℝ) * ((k : ℝ) + 1) * 𝒜        (k : ℝ) * (𝒜        (k : ℝ) + 1 / (k : ℝ)) := by ring
    linarith

private lemma inv_mul_log_sq_le_telescope {k : ℕ} (hk : 3 ≤ k) :
    1 / ((k : ℝ) * (𝒜        (k : ℝ)) ^ 2) ≤
      1 / 𝒜        ((k - 1 : ℕ) : ℝ) - 1 / 𝒜        (k : ℝ) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1) + 1 = k := by omega
    exact_mod_cast this
  have hstep := one_div_succ_le_log_succ_sub_log hk1
  rw [hcast] at hstep
  have hlk_prev : 0 < 𝒜        ((k - 1 : ℕ) : ℝ) := by
    apply 𝓙           
    have : (2 : ℕ) ≤ k - 1 := by omega
    have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlk : 0 < 𝒜        (k : ℝ) := by linarith [one_lt_log_nat hk]
  have hmono : 𝒜        ((k - 1 : ℕ) : ℝ) ≤ 𝒜        (k : ℝ) := by
    apply 𝒱               (by positivity)
    linarith
  have hdiff : 1 / 𝒜        ((k - 1 : ℕ) : ℝ) - 1 / 𝒜        (k : ℝ) =
      (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) /
        (𝒜        ((k - 1 : ℕ) : ℝ) * 𝒜        (k : ℝ)) := by
    field_simp
  rw [hdiff]
  calc 1 / ((k : ℝ) * (𝒜        (k : ℝ)) ^ 2)
      = (1 / (k : ℝ)) / (𝒜        (k : ℝ) * 𝒜        (k : ℝ)) := by ring
    _ ≤ (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) /
        (𝒜        (k : ℝ) * 𝒜        (k : ℝ)) :=
        div_le_div_of_nonneg_right hstep (by positivity)
    _ ≤ (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) /
        (𝒜        ((k - 1 : ℕ) : ℝ) * 𝒜        (k : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_right hmono hlk.le)

private lemma sum_telescope_Icc (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ 𝒞          a b, (g (k + 1) - g k) = g (b + 1) - g a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have ham : a ≤ m := by omega
      have hsplit : 𝒞          a (m + 1) = insert (m + 1) (𝒞          a m) := by
        ext x; simp only [𝒢             , 𝒾                ]; omega
      have hnot : m + 1 ∉ 𝒞          a m := by simp
      rw [hsplit, 𝒽                 hnot, ih ham]
      ring

private lemma sum_inv_mul_succ_le (N : ℕ) :
    ∑ k ∈ 𝒲            N, (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) ≤ 1 / 3 := by
  by_cases hN : N ≤ 3
  · have hzero : ∀ k ∈ 𝒲            N,
        (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) = 0 := by
      intro k hk
      simp only [𝒷               ] at hk
      simp [show ¬ (3 ≤ k) by omega]
    rw [𝓜                  hzero]
    norm_num
  · have hNgt : 3 < N := 𝓣                hN
    have hsplit : ∑ k ∈ 𝒲            N, (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) =
        ∑ k ∈ 𝒞          3 (N - 1), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      rw [← 𝓅                ]
      have hfilt : (𝒲            N).filter (fun k => 3 ≤ k) = 𝒞          3 (N - 1) := by
        ext k; simp only [𝒦                , 𝒷               , 𝒢             ]; omega
      rw [hfilt]
      refine 𝒯                rfl fun k hk => ?_
      simp only [𝒢             ] at hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      field_simp; ring
    rw [hsplit]
    have htel := sum_telescope_Icc (fun k : ℕ => -(1 : ℝ) / (k : ℝ)) 3 (N - 1) (by omega)
    have heq : ∑ k ∈ 𝒞          3 (N - 1), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        ∑ k ∈ 𝒞          3 (N - 1), (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (-(1 : ℝ) / (k : ℝ))) := by
      refine 𝒯                rfl fun k _ => ?_
      push_cast; ring
    rw [heq, htel]
    have hpos : (0 : ℝ) ≤ 1 / (((N - 1 + 1 : ℕ) : ℝ)) := by positivity
    have h3 : -(1 : ℝ) / ((3 : ℕ) : ℝ) = -(1 / 3) := by norm_num
    rw [h3]
    have hneg : -(1 : ℝ) / ((N - 1 + 1 : ℕ) : ℝ) = -(1 / ((N - 1 + 1 : ℕ) : ℝ)) := by ring
    linarith

private lemma sum_inv_mul_log_sq_le (N : ℕ) :
    ∑ k ∈ 𝒲            N, (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * (𝒜        (k : ℝ)) ^ 2) else 0) ≤
      1 / 𝒜        2 := by
  by_cases hN : N ≤ 3
  · have hzero : ∀ k ∈ 𝒲            N,
        (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * (𝒜        (k : ℝ)) ^ 2) else 0) = 0 := by
      intro k hk
      simp only [𝒷               ] at hk
      simp [show ¬ (3 ≤ k) by omega]
    rw [𝓜                  hzero]
    exact div_nonneg zero_le_one log_two_pos.le
  · have hNgt : 3 < N := 𝓣                hN
    rw [← 𝓅                ]
    have hfilt : (𝒲            N).filter (fun k => 3 ≤ k) = 𝒞          3 (N - 1) := by
      ext k; simp only [𝒦                , 𝒷               , 𝒢             ]; omega
    rw [hfilt]
    calc ∑ k ∈ 𝒞          3 (N - 1), (1 : ℝ) / ((k : ℝ) * (𝒜        (k : ℝ)) ^ 2)
        ≤ ∑ k ∈ 𝒞          3 (N - 1),
            (1 / 𝒜        ((k - 1 : ℕ) : ℝ) - 1 / 𝒜        (k : ℝ)) := by
          refine 𝒻                 fun k hk => inv_mul_log_sq_le_telescope (𝒢.mp              hk).1
      _ = ∑ k ∈ 𝒞          2 (N - 2),
            (-(1 / 𝒜        (((k + 1 : ℕ) : ℝ))) - (-(1 / 𝒜        (k : ℝ)))) := by
          refine 𝓈              (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [𝒢             ] at hk ⊢; omega
          · intro a ha b hb hab; simp only [𝒢             ] at ha hb; omega
          · intro k hk; simp only [𝒢             ] at hk
            exact ⟨k + 1, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            simp only [𝒢             ] at hk
            have hk1 : k - 1 + 1 = k := by omega
            rw [hk1]; ring
      _ = -(1 / 𝒜        (((N - 2 + 1 : ℕ) : ℝ))) - (-(1 / 𝒜        ((2 : ℕ) : ℝ))) :=
          sum_telescope_Icc (fun k : ℕ => -(1 / 𝒜        (k : ℝ))) 2 (N - 2) (by omega)
      _ ≤ 1 / 𝒜        2 := by
          have hlogpos : 0 < 𝒜        (((N - 2 + 1 : ℕ) : ℝ)) := by
            apply 𝓙           
            have : (2 : ℕ) ≤ N - 2 + 1 := by omega
            have : (2 : ℝ) ≤ ((N - 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have h1 : 0 ≤ 1 / 𝒜        (((N - 2 + 1 : ℕ) : ℝ)) := by positivity
          have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
          rw [h2]
          linarith

/-! ### Part 3: Elementary asymptotic helpers -/

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : 𝒜        x ≤ 2 * 𝒬         x := by
  have hs : 0 < 𝒬         x := 𝓐.mpr             hx
  have h1 := 𝒰                          hs
  have h2 : 𝒜        x = 2 * 𝒜        (𝒬         x) := by
    conv_lhs => rw [← 𝓑            hx.le]
    rw [𝒹           ]
    ring
  linarith

private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ => 𝒜        x / x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 2 / 𝒬         x) atTop (𝓝 0) from by
    simpa using tendsto_const_nhds.div_atTop 𝓗                      )
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ 𝒜        x := 𝓢               hx
  rw [𝓇                   (div_nonneg hlog0 hx0.le)]
  calc 𝒜        x / x
      ≤ (2 * 𝒬         x) / x := div_le_div_of_nonneg_right (log_le_two_sqrt hx0) hx0.le
    _ = 2 / 𝒬         x := by
        have hs : 𝒬         x ≠ 0 := (𝓐.mpr             hx0).ne'
        field_simp
        rw [𝓑            hx0.le]

private lemma tendsto_log_div_sqrt :
    Tendsto (fun x : ℝ => 𝒜        x / 𝒬         x) atTop (𝓝 0) := by
  have h := tendsto_log_div_self.comp 𝓗                      
  have h2 : Tendsto (fun x : ℝ => 2 * (𝒜        (𝒬         x) / 𝒬         x)) atTop (𝓝 0) := by
    simpa using h.const_mul 2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hlog : 𝒜        x = 2 * 𝒜        (𝒬         x) := by
    conv_lhs => rw [← 𝓑            hx.le]
    rw [𝒹           ]; ring
  rw [hlog]; ring

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ => 𝒜        (n : ℝ)) atTop atTop :=
  𝓭.comp                      tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log_nat :
    Tendsto (fun n : ℕ => 𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) atTop (𝓝 0) :=
  tendsto_log_div_self.comp tendsto_log_nat_atTop

private lemma tendsto_sqrt_pred_atTop :
    Tendsto (fun n : ℕ => 𝒥        (n - 1)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * b + 1, fun n hn => ?_⟩
  exact 𝒵.mpr           (by omega)

private lemma tendsto_log_sqrt_pred_div_log :
    Tendsto (fun n : ℕ => 𝒜        ((𝒥        (n - 1) : ℕ) : ℝ) / 𝒜        (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hup : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
  have hlo : Tendsto (fun n : ℕ => 1 / 2 - 𝒜        2 / 𝒜        (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun n : ℕ => 𝒜        2 / 𝒜        (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with n hn
    set m := 𝒥        (n - 1) with hm_def
    have hm1 : 1 ≤ m := 𝒵.mpr           (by omega)
    have hsq : n ≤ (m + 1) * (m + 1) := by
      have hlt : n - 1 < (m + 1) * (m + 1) := by rw [hm_def]; exact 𝓌                (n - 1)
      omega
    have h2m : m + 1 ≤ 2 * m := by omega
    have h4m : (n : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
      have : n ≤ (2 * m) ^ 2 := by nlinarith
      exact_mod_cast this
    have hln : 0 < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hlog_le : 𝒜        (n : ℝ) ≤ 2 * (𝒜        2 + 𝒜        (m : ℝ)) := by
      calc 𝒜        (n : ℝ)
          ≤ 𝒜        ((2 * (m : ℝ)) ^ 2) := 𝒱               (by positivity) h4m
        _ = 2 * 𝒜        (2 * (m : ℝ)) := by rw [𝒹           ]; ring
        _ = 2 * (𝒜        2 + 𝒜        (m : ℝ)) := by
            rw [𝓱            (by norm_num) hm0.ne']
    rw [le_div_iff₀ hln]
    have : (1 / 2 - 𝒜        2 / 𝒜        (n : ℝ)) * 𝒜        (n : ℝ) =
        𝒜        (n : ℝ) / 2 - 𝒜        2 := by field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 10] with n hn
    set m := 𝒥        (n - 1) with hm_def
    have hm1 : 1 ≤ m := 𝒵.mpr           (by omega)
    have hmsq : (m : ℝ) ^ 2 ≤ (n : ℝ) := by
      have h1 : m * m ≤ n := (𝓀           (n - 1)).trans (𝒿          n 1)
      have h2 : m ^ 2 ≤ n := by rw [sq]; exact h1
      exact_mod_cast h2
    have hln : 0 < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hlog_le : 2 * 𝒜        (m : ℝ) ≤ 𝒜        (n : ℝ) := by
      calc 2 * 𝒜        (m : ℝ)
          = 𝒜        ((m : ℝ) ^ 2) := by rw [𝒹           ]; ring
        _ ≤ 𝒜        (n : ℝ) := 𝒱               (by positivity) hmsq
    rw [div_le_iff₀ hln]
    linarith

/-! ### Part 4: Mertens' second theorem from quantitative PNT -/

private lemma mertens_from_pnt {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2)) :
    ∃ M : ℝ, Tendsto (fun N : ℕ => Sinv N - 𝒜        (𝒜        (N : ℝ))) atTop (𝓝 M) := by
  let E : ℕ → ℝ := fun k => piR k - (k : ℝ) / 𝒜        (k : ℝ)
  let δ : ℕ → ℝ := fun k =>
    1 / (((k : ℝ) + 1) * 𝒜        (k : ℝ)) -
      (𝒜        (𝒜        ((k : ℝ) + 1)) - 𝒜        (𝒜        (k : ℝ)))
  let g : ℕ → ℝ := fun k => if 3 ≤ k then δ k + E k / ((k : ℝ) * ((k : ℝ) + 1)) else 0
  let dom1 : ℕ → ℝ := fun k => if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0
  let dom2 : ℕ → ℝ := fun k => if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * (𝒜        (k : ℝ)) ^ 2) else 0
  have hsum1 : Summable dom1 :=
    summable_of_sum_range_le (fun k => by dsimp [dom1]; split_ifs <;> positivity) sum_inv_mul_succ_le
  have hsum2 : Summable dom2 :=
    summable_of_sum_range_le (fun k => by dsimp [dom2]; split_ifs <;> positivity) sum_inv_mul_log_sq_le
  have hdom : Summable (fun k => dom1 k + C * dom2 k) := hsum1.add (hsum2.mul_left C)
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded hdom fun k => ?_
    dsimp only [g, dom1, dom2]
    split_ifs with hk
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hδ := abs_inv_mul_log_sub_loglog_diff hk
      have hE := hPNT k hk
      have hE' : |E k / ((k : ℝ) * ((k : ℝ) + 1))| ≤ C * (1 / ((k : ℝ) * (𝒜        (k : ℝ)) ^ 2)) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1))]
        calc |E k| / ((k : ℝ) * ((k : ℝ) + 1))
            ≤ (C * ((k : ℝ) / (𝒜        (k : ℝ)) ^ 2)) / ((k : ℝ) * ((k : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hE (by positivity)
          _ = C * (1 / (((k : ℝ) + 1) * (𝒜        (k : ℝ)) ^ 2)) := by field_simp
          _ ≤ C * (1 / ((k : ℝ) * (𝒜        (k : ℝ)) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC0
              apply div_le_div_of_nonneg_left zero_le_one
              · have := one_lt_log_nat hk; positivity
              · have := one_lt_log_nat hk; nlinarith
      rw [𝓋               ]
      exact (abs_add_le _ _).trans (add_le_add hδ hE')
    · simp
  let c0 : ℝ := 1 / 2 - piR 2 / 3 - 𝒜        (𝒜        3)
  refine ⟨c0 + ∑' k, g k, ?_⟩
  have hpi_div : Tendsto (fun N : ℕ => piR N / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun N : ℕ => (1 + C) / 𝒜        (N : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog1 : (1 : ℝ) < 𝒜        (N : ℝ) := one_lt_log_nat hN
    rw [𝓇                   (div_nonneg (piR_nonneg N) hN0.le)]
    have hup := (abs_le.mp (hPNT N hN)).2
    have hbound : piR N ≤ (1 + C) * ((N : ℝ) / 𝒜        (N : ℝ)) := by
      have hsq : (N : ℝ) / (𝒜        (N : ℝ)) ^ 2 ≤ (N : ℝ) / 𝒜        (N : ℝ) := by
        apply div_le_div_of_nonneg_left hN0.le (by linarith)
        nlinarith
      nlinarith
    calc piR N / (N : ℝ)
        ≤ ((1 + C) * ((N : ℝ) / 𝒜        (N : ℝ))) / (N : ℝ) :=
          div_le_div_of_nonneg_right hbound hN0.le
      _ = (1 + C) / 𝒜        (N : ℝ) := by field_simp
  have hpartial : Tendsto (fun N : ℕ => ∑ k ∈ 𝒲            N, g k) atTop (𝓝 (∑' k, g k)) :=
    hg_sum.hasSum.tendsto_sum_nat
  have hcomb : Tendsto (fun N : ℕ =>
      c0 + piR N / (N : ℝ) + ∑ k ∈ 𝒲            N, g k)
      atTop (𝓝 (c0 + ∑' k, g k)) := by
    have hc : Tendsto (fun _ : ℕ => c0) atTop (𝓝 c0) := tendsto_const_nhds
    have h1 := (hc.add hpi_div).add hpartial
    simpa only [add_zero] using h1
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  unfold Sinv
  rw [sum_primes_eq_sum_diff (fun k : ℕ => (1 : ℝ) / (k : ℝ)) N (by omega)]
  rw [sum_by_parts (fun k : ℕ => (1 : ℝ) / (k : ℝ)) N (by omega)]
  have hrange : ∑ k ∈ 𝒲            N, g k =
      ∑ k ∈ 𝒞          3 (N - 1), (δ k + E k / ((k : ℝ) * ((k : ℝ) + 1))) := by
    dsimp only [g]
    rw [← 𝓅                ]
    have hfilt : (𝒲            N).filter (fun k => 3 ≤ k) = 𝒞          3 (N - 1) := by
      ext k; simp only [𝒦                , 𝒷               , 𝒢             ]; omega
    rw [hfilt]
  rw [hrange]
  have hsum_eq : ∑ k ∈ 𝒞          3 (N - 1), piR k * ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      (𝒜        (𝒜        (N : ℝ)) - 𝒜        (𝒜        3)) +
        ∑ k ∈ 𝒞          3 (N - 1), (δ k + E k / ((k : ℝ) * ((k : ℝ) + 1))) := by
    have htel := sum_telescope_Icc (fun k : ℕ => 𝒜        (𝒜        (k : ℝ))) 3 (N - 1) (by omega)
    have hN1 : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
      have : N - 1 + 1 = N := by omega
      exact_mod_cast this
    rw [hN1] at htel
    have h3cast : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [h3cast] at htel
    rw [← htel, ← 𝒳                     ]
    refine 𝒯                rfl fun k hk => ?_
    simp only [𝒢             ] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hlk0 : (0 : ℝ) < 𝒜        (k : ℝ) := by linarith [one_lt_log_nat hk.1]
    dsimp only [δ, E]
    push_cast
    field_simp
    ring
  rw [hsum_eq]
  dsimp only [c0]
  norm_num
  ring

/-! ### Part 5: Secondary prime sum converges to `log 2` -/

private lemma log_gap_half {n k : ℕ} (_hn : 100 ≤ n) (hk : k ≤ 𝒥        (n - 1)) (hk1 : 1 ≤ k) :
    𝒜        (n : ℝ) / 2 ≤ 𝒜        (n : ℝ) - 𝒜        (k : ℝ) := by
  have hksq : (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h1 : k * k ≤ 𝒥        (n - 1) * 𝒥        (n - 1) := 𝓔              hk hk
    have h2 : 𝒥        (n - 1) * 𝒥        (n - 1) ≤ n :=
      (𝓀           (n - 1)).trans (𝒿          n 1)
    have h3 : k ^ 2 ≤ n := by rw [sq]; exact h1.trans h2
    exact_mod_cast h3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlog : 2 * 𝒜        (k : ℝ) ≤ 𝒜        (n : ℝ) := by
    calc 2 * 𝒜        (k : ℝ) = 𝒜        ((k : ℝ) ^ 2) := by rw [𝒹           ]; ring
      _ ≤ 𝒜        (n : ℝ) := 𝒱               (by positivity) hksq
  linarith

private lemma sum_inv_k_logk_le {n : ℕ} (hn : 100 ≤ n) :
    ∑ k ∈ 𝒞          4 (𝒥        (n - 1)), (1 : ℝ) / ((k : ℝ) * 𝒜        (k : ℝ)) ≤
      𝒜        (𝒜        (n : ℝ)) := by
  set m := 𝒥        (n - 1)
  have hm4 : 4 ≤ m := 𝒵.mpr           (by omega)
  have hstep : ∀ k ∈ 𝒞          4 m,
      (1 : ℝ) / ((k : ℝ) * 𝒜        (k : ℝ)) ≤
        𝒜        (𝒜        (k : ℝ)) - 𝒜        (𝒜        ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    simp only [𝒢             ] at hk
    have hk1 : 1 ≤ k - 1 := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    have hd := one_div_succ_le_log_succ_sub_log hk1
    rw [hcast] at hd
    have hlk : (1 : ℝ) < 𝒜        (k : ℝ) := one_lt_log_nat (by omega)
    have hlk_prev : (1 : ℝ) < 𝒜        ((k - 1 : ℕ) : ℝ) := one_lt_log_nat (by omega)
    have hlk_prev0 : 0 < 𝒜        ((k - 1 : ℕ) : ℝ) := by linarith
    set δ := 𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hd
    have hll : 𝒜        (𝒜        (k : ℝ)) - 𝒜        (𝒜        ((k - 1 : ℕ) : ℝ)) =
        𝒜        (1 + δ / 𝒜        ((k - 1 : ℕ) : ℝ)) := by
      rw [← 𝒶            (by linarith) hlk_prev0.ne']
      congr 1; field_simp [δ]; ring
    rw [hll]
    have hfrac : (δ / 𝒜        ((k - 1 : ℕ) : ℝ)) / (1 + δ / 𝒜        ((k - 1 : ℕ) : ℝ)) =
        δ / 𝒜        (k : ℝ) := by
      have : 𝒜        ((k - 1 : ℕ) : ℝ) + δ = 𝒜        (k : ℝ) := by dsimp [δ]; ring
      field_simp; linarith
    calc (1 : ℝ) / ((k : ℝ) * 𝒜        (k : ℝ))
        = (1 / (k : ℝ)) / 𝒜        (k : ℝ) := by rw [div_div]
      _ ≤ δ / 𝒜        (k : ℝ) := div_le_div_of_nonneg_right hd (by linarith)
      _ = (δ / 𝒜        ((k - 1 : ℕ) : ℝ)) / (1 + δ / 𝒜        ((k - 1 : ℕ) : ℝ)) := hfrac.symm
      _ ≤ 𝒜        (1 + δ / 𝒜        ((k - 1 : ℕ) : ℝ)) :=
          div_one_add_le_log_one_add (div_pos hδ0 hlk_prev0)
  calc ∑ k ∈ 𝒞          4 m, (1 : ℝ) / ((k : ℝ) * 𝒜        (k : ℝ))
      ≤ ∑ k ∈ 𝒞          4 m,
          (𝒜        (𝒜        (k : ℝ)) - 𝒜        (𝒜        ((k - 1 : ℕ) : ℝ))) :=
        𝒻                 hstep
    _ = ∑ k ∈ 𝒞          3 (m - 1),
          (𝒜        (𝒜        (((k + 1 : ℕ) : ℝ))) - 𝒜        (𝒜        (k : ℝ))) := by
        refine 𝓈              (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [𝒢             ] at hk ⊢; omega
        · intro a ha b hb hab; simp only [𝒢             ] at ha hb; omega
        · intro k hk; simp only [𝒢             ] at hk
          exact ⟨k + 1, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [𝒢             ] at hk
          have : k - 1 + 1 = k := by omega
          rw [this]
    _ = 𝒜        (𝒜        (((m - 1 + 1 : ℕ) : ℝ))) - 𝒜        (𝒜        ((3 : ℕ) : ℝ)) :=
        sum_telescope_Icc (fun k : ℕ => 𝒜        (𝒜        (k : ℝ))) 3 (m - 1) (by omega)
    _ ≤ 𝒜        (𝒜        (n : ℝ)) := by
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]
        have hlog3 : 0 ≤ 𝒜        (𝒜        ((3 : ℕ) : ℝ)) := by
          apply 𝓢              
          have := one_lt_log_three; norm_num; linarith
        have hmn : (m : ℝ) ≤ (n : ℝ) := by
          have : m ≤ n := (𝓓                (n - 1)).trans (𝒿          n 1)
          exact_mod_cast this
        have hll : 𝒜        (𝒜        (m : ℝ)) ≤ 𝒜        (𝒜        (n : ℝ)) := by
          apply 𝒱               (by linarith [one_lt_log_nat (show 3 ≤ m by omega)])
          exact 𝒱               (by positivity) hmn
        linarith

private noncomputable def fnAux (n k : ℕ) : ℝ :=
  𝒜        (k : ℝ) / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ)))

private noncomputable def aAux (k : ℕ) : ℝ := (k : ℝ) / 𝒜        (k : ℝ)

private noncomputable def HAux (n k : ℕ) : ℝ :=
  -𝒜        (𝒜        (n : ℝ) - 𝒜        (k : ℝ))

private lemma sec_bound_piece1 {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2))
    {n : ℕ} (hn : 100 ≤ n) :
    let m := 𝒥        (n - 1)
    |fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m| ≤
      (6 + 4 * C) / 𝒜        (n : ℝ) := by
  intro m
  have hm9 : 9 ≤ m := 𝒵.mpr           (by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hgap_m : 𝒜        (n : ℝ) / 2 ≤ 𝒜        (n : ℝ) - 𝒜        (m : ℝ) :=
    log_gap_half hn le_rfl (by omega)
  have hgap_3 : 𝒜        (n : ℝ) / 2 ≤ 𝒜        (n : ℝ) - 𝒜        3 := by
    have := log_gap_half hn (show 3 ≤ m by omega) (by omega)
    norm_num at this; exact this
  have hgap_2 : 𝒜        (n : ℝ) / 2 ≤ 𝒜        (n : ℝ) - 𝒜        2 := by
    have := log_gap_half hn (show 2 ≤ m by omega) (by omega)
    norm_num at this; exact this
  have hf2 : |fnAux n 2| ≤ 1 / 𝒜        (n : ℝ) := by
    have hd2 : 0 < 𝒜        (n : ℝ) - 𝒜        2 := by linarith
    have hpos : 0 ≤ fnAux n 2 := by
      unfold fnAux; norm_num; exact div_nonneg log_two_pos.le (by linarith)
    rw [abs_of_nonneg hpos]
    unfold fnAux
    have h2c : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2c]
    have hlog2_lt : 𝒜        2 ≤ 1 := by
      have := 𝒰                          (show (0 : ℝ) < 2 by norm_num); linarith
    calc 𝒜        2 / (2 * (𝒜        (n : ℝ) - 𝒜        2))
        ≤ 1 / (2 * (𝒜        (n : ℝ) / 2)) :=
          div_le_div₀ zero_le_one hlog2_lt (by positivity) (by linarith)
      _ = 1 / 𝒜        (n : ℝ) := by ring
  have hf3 : |piR 2 * fnAux n 3| ≤ 2 / 𝒜        (n : ℝ) := by
    have hpi2 : piR 2 = 1 := by
      unfold piR
      have : 𝒩                 2 = 1 := by decide
      rw [this]; norm_num
    rw [hpi2, one_mul]
    have hd3 : 0 < 𝒜        (n : ℝ) - 𝒜        3 := by linarith
    have h3c : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    have hpos : 0 ≤ fnAux n 3 := by
      unfold fnAux; rw [h3c]; exact div_nonneg (by linarith [one_lt_log_three]) (by positivity)
    rw [abs_of_nonneg hpos]
    unfold fnAux; rw [h3c]
    have hlog3_le : 𝒜        3 ≤ 2 := by
      have := 𝒰                          (show (0 : ℝ) < 3 by norm_num); linarith
    calc 𝒜        3 / (3 * (𝒜        (n : ℝ) - 𝒜        3))
        ≤ 2 / (3 * (𝒜        (n : ℝ) / 2)) :=
          div_le_div₀ (by norm_num) hlog3_le (by positivity) (by linarith)
      _ ≤ 2 / 𝒜        (n : ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) hln0; linarith
  have ha3 : |aAux 3 * fnAux n 3| ≤ 2 / 𝒜        (n : ℝ) := by
    have h3c : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    have hlk3 : 𝒜        3 ≠ 0 := (by linarith [one_lt_log_three] : (0 : ℝ) < _).ne'
    have heq : aAux 3 * fnAux n 3 = 1 / (𝒜        (n : ℝ) - 𝒜        3) := by
      unfold aAux fnAux; rw [h3c]; field_simp
    have hd3 : 0 < 𝒜        (n : ℝ) - 𝒜        3 := by linarith
    rw [heq, abs_of_pos (div_pos one_pos hd3)]
    calc 1 / (𝒜        (n : ℝ) - 𝒜        3)
        ≤ 1 / (𝒜        (n : ℝ) / 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hgap_3
      _ = 2 / 𝒜        (n : ℝ) := by ring
  have hEm : |(piR m - aAux m) * fnAux n m| ≤ 2 * C / 𝒜        (n : ℝ) := by
    have hEm_b := hPNT m (by omega)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlm1 : (1 : ℝ) < 𝒜        (m : ℝ) := one_lt_log_nat (by omega)
    have hdm : 0 < 𝒜        (n : ℝ) - 𝒜        (m : ℝ) := by linarith
    have hfm0 : 0 ≤ fnAux n m := by
      unfold fnAux; exact div_nonneg (by linarith) (mul_nonneg hm0.le hdm.le)
    rw [abs_mul, abs_of_nonneg hfm0]
    calc |piR m - aAux m| * fnAux n m
        ≤ (C * ((m : ℝ) / (𝒜        (m : ℝ)) ^ 2)) *
            (𝒜        (m : ℝ) / ((m : ℝ) * (𝒜        (n : ℝ) - 𝒜        (m : ℝ)))) :=
          mul_le_mul_of_nonneg_right hEm_b hfm0
      _ = C / (𝒜        (m : ℝ) * (𝒜        (n : ℝ) - 𝒜        (m : ℝ))) := by
          have hlm_ne : 𝒜        (m : ℝ) ≠ 0 := by linarith
          field_simp
      _ ≤ C / (1 * (𝒜        (n : ℝ) / 2)) := by
          apply div_le_div_of_nonneg_left hC0 (by positivity)
          nlinarith
      _ = 2 * C / 𝒜        (n : ℝ) := by ring
  have htri1 := abs_add_le (fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3)
    ((piR m - aAux m) * fnAux n m)
  have htri2 := abs_add_le (fnAux n 2 - piR 2 * fnAux n 3) (aAux 3 * fnAux n 3)
  have htri3 := abs_sub (fnAux n 2) (piR 2 * fnAux n 3)
  have hcomb : 1 / 𝒜        (n : ℝ) + 2 / 𝒜        (n : ℝ) + 2 / 𝒜        (n : ℝ) +
      2 * C / 𝒜        (n : ℝ) ≤ (6 + 4 * C) / 𝒜        (n : ℝ) := by
    rw [show 1 / 𝒜        (n : ℝ) + 2 / 𝒜        (n : ℝ) + 2 / 𝒜        (n : ℝ) +
      2 * C / 𝒜        (n : ℝ) = (5 + 2 * C) / 𝒜        (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hln0.le
  linarith

private lemma sec_bound_piece2 {n : ℕ} (hn : 100 ≤ n) :
    let m := 𝒥        (n - 1)
    |∑ k ∈ 𝒞          4 m, ((aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ)) * fnAux n k| ≤
      4 * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) := by
  intro m
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  calc |∑ k ∈ 𝒞          4 m, ((aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ)) * fnAux n k|
      ≤ ∑ k ∈ 𝒞          4 m, |((aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ)) * fnAux n k| :=
        𝓂                         _ _
    _ ≤ ∑ k ∈ 𝒞          4 m, (4 / 𝒜        (n : ℝ)) * ((1 : ℝ) / ((k : ℝ) * 𝒜        (k : ℝ))) := by
        refine 𝒻                 fun k hk => ?_
        simp only [𝒢             ] at hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hkm1 : 1 ≤ k - 1 := by omega
        have hkp0 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkm1
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : (k - 1) + 1 = k := by omega
          exact_mod_cast this
        have hlk : (1 : ℝ) < 𝒜        (k : ℝ) := one_lt_log_nat (by omega)
        have hlk_prev : (1 : ℝ) < 𝒜        ((k - 1 : ℕ) : ℝ) := one_lt_log_nat (by omega)
        have hgap_k := log_gap_half hn hk.2 (by omega)
        have hdk : 0 < 𝒜        (n : ℝ) - 𝒜        (k : ℝ) := by linarith
        have hdiff_a : (aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ) =
            -(((k - 1 : ℕ) : ℝ) * (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) /
              (𝒜        ((k - 1 : ℕ) : ℝ) * 𝒜        (k : ℝ))) := by
          unfold aAux
          have hlk_ne : 𝒜        (k : ℝ) ≠ 0 := by linarith
          have hlkp_ne : 𝒜        ((k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
          have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := hcast.symm
          field_simp [hlk_ne, hlkp_ne]
          rw [hk_eq]; ring
        have hlog_step : 𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ) ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
          rw [← hcast]; exact log_succ_sub_log_le hkm1
        have hlog_step0 : 0 ≤ 𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ) := by
          have := one_div_succ_le_log_succ_sub_log hkm1
          rw [hcast] at this; linarith [show (0 : ℝ) < 1 / k by positivity]
        have hnum_le : ((k - 1 : ℕ) : ℝ) * (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
          calc ((k - 1 : ℕ) : ℝ) * (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ))
              ≤ ((k - 1 : ℕ) : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog_step hkp0.le
            _ = 1 := by field_simp
        have hlog_double : 𝒜        (k : ℝ) ≤ 2 * 𝒜        ((k - 1 : ℕ) : ℝ) := by
          have hsq : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
            have : j + 4 ≤ (j + 3) ^ 2 := by nlinarith
            have hsub : j + 4 - 1 = j + 3 := by omega
            rw [hsub]; exact_mod_cast this
          calc 𝒜        (k : ℝ)
              ≤ 𝒜        (((k - 1 : ℕ) : ℝ) ^ 2) := 𝒱               hk0 hsq
            _ = 2 * 𝒜        ((k - 1 : ℕ) : ℝ) := by rw [𝒹           ]; ring
        have hfk0 : 0 ≤ fnAux n k := by
          unfold fnAux; exact div_nonneg (by linarith) (mul_nonneg hk0.le hdk.le)
        have hfrac0 : 0 ≤ ((k - 1 : ℕ) : ℝ) * (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) /
            (𝒜        ((k - 1 : ℕ) : ℝ) * 𝒜        (k : ℝ)) :=
          div_nonneg (mul_nonneg hkp0.le hlog_step0) (mul_nonneg (by linarith) (by linarith))
        rw [abs_mul, hdiff_a, abs_neg, abs_of_nonneg hfrac0, abs_of_nonneg hfk0]
        unfold fnAux
        have hsimp : ((k - 1 : ℕ) : ℝ) * (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) /
            (𝒜        ((k - 1 : ℕ) : ℝ) * 𝒜        (k : ℝ)) *
            (𝒜        (k : ℝ) / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ)))) =
            (((k - 1 : ℕ) : ℝ) * (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ))) /
              ((k : ℝ) * 𝒜        ((k - 1 : ℕ) : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) := by
          have hlk_ne : 𝒜        (k : ℝ) ≠ 0 := by linarith
          field_simp
        rw [hsimp]
        calc (((k - 1 : ℕ) : ℝ) * (𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ))) /
              ((k : ℝ) * 𝒜        ((k - 1 : ℕ) : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ)))
            ≤ 1 / ((k : ℝ) * (𝒜        (k : ℝ) / 2) * (𝒜        (n : ℝ) / 2)) := by
              have hden_pos : 0 < (k : ℝ) * (𝒜        (k : ℝ) / 2) * (𝒜        (n : ℝ) / 2) := by
                have : 0 < 𝒜        (k : ℝ) / 2 := by linarith
                positivity
              apply div_le_div₀ zero_le_one hnum_le hden_pos
              have h1 : (k : ℝ) * (𝒜        (k : ℝ) / 2) ≤ (k : ℝ) * 𝒜        ((k - 1 : ℕ) : ℝ) := by
                nlinarith
              exact mul_le_mul h1 hgap_k (by positivity) (by nlinarith)
          _ = (4 / 𝒜        (n : ℝ)) * (1 / ((k : ℝ) * 𝒜        (k : ℝ))) := by ring
    _ = (4 / 𝒜        (n : ℝ)) * ∑ k ∈ 𝒞          4 m, (1 : ℝ) / ((k : ℝ) * 𝒜        (k : ℝ)) := by
        rw [← 𝓎             ]
    _ ≤ (4 / 𝒜        (n : ℝ)) * 𝒜        (𝒜        (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_k_logk_le hn) (by positivity)
    _ = 4 * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) := by ring

private lemma sec_bound_piece3 {n : ℕ} (hn : 100 ≤ n) :
    let m := 𝒥        (n - 1)
    |∑ k ∈ 𝒞          4 m,
      (1 / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) - (HAux n k - HAux n (k - 1)))| ≤
      4 / 𝒜        (n : ℝ) := by
  intro m
  have hln1 : (1 : ℝ) < 𝒜        (n : ℝ) := one_lt_log_nat (by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith
  calc |∑ k ∈ 𝒞          4 m,
        (1 / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) - (HAux n k - HAux n (k - 1)))|
      ≤ ∑ k ∈ 𝒞          4 m,
        |1 / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) - (HAux n k - HAux n (k - 1))| :=
        𝓂                         _ _
    _ ≤ ∑ k ∈ 𝒞          4 m,
        (4 / 𝒜        (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
        refine 𝒻                 fun k hk => ?_
        simp only [𝒢             ] at hk
        have hkm1 : 1 ≤ k - 1 := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : (k - 1) + 1 = k := by omega
          exact_mod_cast this
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hkp0 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkm1
        have hgap_k := log_gap_half hn hk.2 (by omega)
        have hd_lo : 1 / (k : ℝ) ≤ 𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ) := by
          have := one_div_succ_le_log_succ_sub_log hkm1; rwa [hcast] at this
        have hd_hi : 𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ) ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
          rw [← hcast]; exact log_succ_sub_log_le hkm1
        set δ := 𝒜        (k : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)
        set L := 𝒜        (n : ℝ) - 𝒜        (k : ℝ)
        have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hd_lo
        have hL0 : 0 < L := by linarith
        have hHdiff : HAux n k - HAux n (k - 1) = 𝒜        (1 + δ / L) := by
          unfold HAux
          rw [show -𝒜        L - -𝒜        (𝒜        (n : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) =
            𝒜        (𝒜        (n : ℝ) - 𝒜        ((k - 1 : ℕ) : ℝ)) - 𝒜        L by ring]
          rw [← 𝒶            (by linarith) hL0.ne']
          congr 1; field_simp [δ, L]; ring
        rw [hHdiff, abs_le]
        constructor
        · have hup : 𝒜        (1 + δ / L) ≤ 1 / (((k - 1 : ℕ) : ℝ) * L) := by
            calc 𝒜        (1 + δ / L)
                ≤ δ / L := log_one_add_le (by positivity)
              _ ≤ (1 / ((k - 1 : ℕ) : ℝ)) / L := div_le_div_of_nonneg_right hd_hi hL0.le
              _ = 1 / (((k - 1 : ℕ) : ℝ) * L) := by rw [div_div]
          have hdiff : 1 / (((k - 1 : ℕ) : ℝ) * L) - 1 / ((k : ℝ) * L) =
              1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) * L) := by
            have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := hcast.symm
            field_simp [hkp0.ne', hk0.ne', hL0.ne']; rw [hk_eq]; ring
          have hbound : 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) * L) ≤
              (4 / 𝒜        (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
            rw [show (4 / 𝒜        (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) =
              1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) * (𝒜        (n : ℝ) / 4)) by ring]
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            have : 𝒜        (n : ℝ) / 4 ≤ L := by linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
          linarith
        · have hlo : 1 / ((k : ℝ) * (L + δ)) ≤ 𝒜        (1 + δ / L) := by
            have hfrac : (δ / L) / (1 + δ / L) = δ / (L + δ) := by field_simp
            calc 1 / ((k : ℝ) * (L + δ))
                = (1 / (k : ℝ)) / (L + δ) := by rw [div_div]
              _ ≤ δ / (L + δ) := div_le_div_of_nonneg_right hd_lo (by positivity)
              _ = (δ / L) / (1 + δ / L) := hfrac.symm
              _ ≤ 𝒜        (1 + δ / L) := div_one_add_le_log_one_add (by positivity)
          have hdiff : 1 / ((k : ℝ) * L) - 1 / ((k : ℝ) * (L + δ)) =
              δ / ((k : ℝ) * L * (L + δ)) := by
            field_simp; ring
          have hbound : δ / ((k : ℝ) * L * (L + δ)) ≤
              (4 / 𝒜        (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
            calc δ / ((k : ℝ) * L * (L + δ))
                ≤ (1 / ((k - 1 : ℕ) : ℝ)) / ((k : ℝ) * (𝒜        (n : ℝ) / 2) * (𝒜        (n : ℝ) / 2)) := by
                  apply div_le_div₀ (by positivity) hd_hi (by positivity)
                  have h1 : (k : ℝ) * (𝒜        (n : ℝ) / 2) ≤ (k : ℝ) * L :=
                    mul_le_mul_of_nonneg_left hgap_k hk0.le
                  exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
              _ = (4 / (𝒜        (n : ℝ)) ^ 2) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by ring
              _ ≤ (4 / 𝒜        (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  apply div_le_div_of_nonneg_left (by norm_num) hln0
                  nlinarith
          linarith
    _ = (4 / 𝒜        (n : ℝ)) * ∑ k ∈ 𝒞          4 m, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        rw [← 𝓎             ]
    _ ≤ (4 / 𝒜        (n : ℝ)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hm4 : 4 ≤ m := 𝒵.mpr           (by omega)
        have hshift : ∑ k ∈ 𝒞          4 m, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) =
            ∑ k ∈ 𝒲            m, (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) := by
          rw [← 𝓅                ]
          have hfilt : (𝒲            m).filter (fun k => 3 ≤ k) = 𝒞          3 (m - 1) := by
            ext k; simp only [𝒦                , 𝒷               , 𝒢             ]; omega
          rw [hfilt]
          refine 𝓈              (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [𝒢             ] at hk ⊢; omega
          · intro x hx y hy hxy; simp only [𝒢             ] at hx hy; omega
          · intro k hk; simp only [𝒢             ] at hk
            exact ⟨k + 1, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [𝒢             ] at hk
            have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
              have : (k - 1) + 1 = k := by omega
              exact_mod_cast this
            rw [hcast]
        rw [hshift]
        exact (sum_inv_mul_succ_le m).trans (by norm_num)
    _ = 4 / 𝒜        (n : ℝ) := by ring

private lemma sec_bound_piece4 {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2))
    {n : ℕ} (hn : 100 ≤ n) :
    let m := 𝒥        (n - 1)
    |∑ k ∈ 𝒞          3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1))| ≤
      (12 * C) * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) := by
  intro m
  have hm9 : 9 ≤ m := 𝒵.mpr           (by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hterm : ∀ k ∈ 𝒞          3 (m - 1),
      |(piR k - aAux k) * (fnAux n k - fnAux n (k + 1))| ≤
        (12 * C / 𝒜        (n : ℝ)) * (1 / (((k + 1 : ℕ) : ℝ) * 𝒜        (((k + 1 : ℕ) : ℝ)))) := by
    intro k hk
    simp only [𝒢             ] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlk : (1 : ℝ) < 𝒜        (k : ℝ) := one_lt_log_nat hk.1
    have hlk1 : (1 : ℝ) < 𝒜        (((k + 1 : ℕ) : ℝ)) := one_lt_log_nat (by omega)
    have hgap_k := log_gap_half (k := k) hn (by omega) (by omega)
    have hgap_k1 := log_gap_half (k := k + 1) hn (by omega) (by omega)
    have hdiff_f : |fnAux n k - fnAux n (k + 1)| ≤
        6 * 𝒜        (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * 𝒜        (n : ℝ)) := by
      set gk := 𝒜        (k : ℝ) / (𝒜        (n : ℝ) - 𝒜        (k : ℝ))
      set gk1 := 𝒜        (((k + 1 : ℕ) : ℝ)) / (𝒜        (n : ℝ) - 𝒜        (((k + 1 : ℕ) : ℝ)))
      have hdk_ne : 𝒜        (n : ℝ) - 𝒜        (k : ℝ) ≠ 0 := by linarith
      have hdk1_ne : 𝒜        (n : ℝ) - 𝒜        (((k + 1 : ℕ) : ℝ)) ≠ 0 := by linarith
      have hdecomp : fnAux n k - fnAux n (k + 1) =
          gk / ((k : ℝ) * ((k : ℝ) + 1)) - (gk1 - gk) / ((k : ℝ) + 1) := by
        unfold fnAux
        have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        dsimp only [gk, gk1]
        rw [hc1] at hdk1_ne ⊢
        field_simp [hdk_ne, hdk1_ne]
        ring
      have hgk_bound : 0 ≤ gk ∧ gk ≤ 2 * 𝒜        (k : ℝ) / 𝒜        (n : ℝ) := by
        constructor
        · dsimp only [gk]; exact div_nonneg (by linarith) (by linarith)
        · dsimp only [gk]
          calc 𝒜        (k : ℝ) / (𝒜        (n : ℝ) - 𝒜        (k : ℝ))
              ≤ 𝒜        (k : ℝ) / (𝒜        (n : ℝ) / 2) :=
                div_le_div_of_nonneg_left (by linarith) (by positivity) hgap_k
            _ = 2 * 𝒜        (k : ℝ) / 𝒜        (n : ℝ) := by ring
      have hdg_eq : gk1 - gk =
          𝒜        (n : ℝ) * (𝒜        (((k + 1 : ℕ) : ℝ)) - 𝒜        (k : ℝ)) /
            ((𝒜        (n : ℝ) - 𝒜        (((k + 1 : ℕ) : ℝ))) *
              (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) := by
        dsimp only [gk, gk1]
        field_simp [hdk_ne, hdk1_ne]
        ring
      have hd_step : 𝒜        (((k + 1 : ℕ) : ℝ)) - 𝒜        (k : ℝ) ≤ 1 / (k : ℝ) := by
        push_cast; exact log_succ_sub_log_le (by omega)
      have hd_pos : 0 ≤ 𝒜        (((k + 1 : ℕ) : ℝ)) - 𝒜        (k : ℝ) := by
        push_cast
        linarith [one_div_succ_le_log_succ_sub_log (show 1 ≤ k by omega),
          show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hdg_bound : 0 ≤ gk1 - gk ∧ gk1 - gk ≤ 4 / ((k : ℝ) * 𝒜        (n : ℝ)) := by
        rw [hdg_eq]
        constructor
        · exact div_nonneg (mul_nonneg hln0.le hd_pos) (mul_nonneg (by linarith) (by linarith))
        · calc 𝒜        (n : ℝ) * (𝒜        (((k + 1 : ℕ) : ℝ)) - 𝒜        (k : ℝ)) /
                ((𝒜        (n : ℝ) - 𝒜        (((k + 1 : ℕ) : ℝ))) *
                  (𝒜        (n : ℝ) - 𝒜        (k : ℝ)))
              ≤ 𝒜        (n : ℝ) * (1 / (k : ℝ)) /
                  ((𝒜        (n : ℝ) / 2) * (𝒜        (n : ℝ) / 2)) := by
                apply div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hd_step hln0.le) (by positivity)
                  (mul_le_mul hgap_k1 hgap_k (by positivity) (by linarith))
            _ = 4 / ((k : ℝ) * 𝒜        (n : ℝ)) := by field_simp; ring
      rw [hdecomp]
      calc |gk / ((k : ℝ) * ((k : ℝ) + 1)) - (gk1 - gk) / ((k : ℝ) + 1)|
          ≤ |gk / ((k : ℝ) * ((k : ℝ) + 1))| + |(gk1 - gk) / ((k : ℝ) + 1)| := abs_sub _ _
        _ = gk / ((k : ℝ) * ((k : ℝ) + 1)) + (gk1 - gk) / ((k : ℝ) + 1) := by
            rw [abs_of_nonneg (div_nonneg hgk_bound.1 (by positivity)),
              abs_of_nonneg (div_nonneg hdg_bound.1 (by positivity))]
        _ ≤ (2 * 𝒜        (k : ℝ) / 𝒜        (n : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) +
              (4 / ((k : ℝ) * 𝒜        (n : ℝ))) / ((k : ℝ) + 1) :=
            add_le_add (div_le_div_of_nonneg_right hgk_bound.2 (by positivity))
              (div_le_div_of_nonneg_right hdg_bound.2 (by positivity))
        _ = (2 * 𝒜        (k : ℝ) + 4) / ((k : ℝ) * ((k : ℝ) + 1) * 𝒜        (n : ℝ)) := by
            field_simp
        _ ≤ (6 * 𝒜        (k : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1) * 𝒜        (n : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlog_double : 𝒜        (((k + 1 : ℕ) : ℝ)) ≤ 2 * 𝒜        (k : ℝ) := by
      have hsq : (((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 := by
        have : k + 1 ≤ k ^ 2 := by nlinarith [hk.1]
        exact_mod_cast this
      calc 𝒜        (((k + 1 : ℕ) : ℝ))
          ≤ 𝒜        ((k : ℝ) ^ 2) := 𝒱               (by positivity) hsq
        _ = 2 * 𝒜        (k : ℝ) := by rw [𝒹           ]; ring
    rw [abs_mul]
    calc |piR k - aAux k| * |fnAux n k - fnAux n (k + 1)|
        ≤ (C * ((k : ℝ) / (𝒜        (k : ℝ)) ^ 2)) *
            (6 * 𝒜        (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * 𝒜        (n : ℝ))) :=
          mul_le_mul (hPNT k hk.1) hdiff_f (abs_nonneg _) (by positivity)
      _ = (6 * C / 𝒜        (n : ℝ)) * (1 / (((k : ℝ) + 1) * 𝒜        (k : ℝ))) := by
          have hlk_ne : 𝒜        (k : ℝ) ≠ 0 := by linarith
          field_simp
      _ ≤ (12 * C / 𝒜        (n : ℝ)) *
            (1 / (((k + 1 : ℕ) : ℝ) * 𝒜        (((k + 1 : ℕ) : ℝ)))) := by
          rw [show (12 * C / 𝒜        (n : ℝ)) * (1 / (((k + 1 : ℕ) : ℝ) * 𝒜        (((k + 1 : ℕ) : ℝ)))) =
            (6 * C / 𝒜        (n : ℝ)) * (1 / (((k + 1 : ℕ) : ℝ) * (𝒜        (((k + 1 : ℕ) : ℝ)) / 2))) by ring]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpos_den : 0 < ((k + 1 : ℕ) : ℝ) * (𝒜        (((k + 1 : ℕ) : ℝ)) / 2) := by
            have : 0 < 𝒜        (((k + 1 : ℕ) : ℝ)) / 2 := by linarith
            positivity
          apply div_le_div_of_nonneg_left zero_le_one hpos_den
          have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
          rw [hc1] at hlog_double ⊢
          nlinarith
  calc |∑ k ∈ 𝒞          3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1))|
      ≤ ∑ k ∈ 𝒞          3 (m - 1), |(piR k - aAux k) * (fnAux n k - fnAux n (k + 1))| :=
        𝓂                         _ _
    _ ≤ ∑ k ∈ 𝒞          3 (m - 1),
          (12 * C / 𝒜        (n : ℝ)) * (1 / (((k + 1 : ℕ) : ℝ) * 𝒜        (((k + 1 : ℕ) : ℝ)))) :=
        𝒻                 hterm
    _ = (12 * C / 𝒜        (n : ℝ)) *
          ∑ k ∈ 𝒞          3 (m - 1), (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * 𝒜        (((k + 1 : ℕ) : ℝ))) := by
        rw [← 𝓎             ]
    _ = (12 * C / 𝒜        (n : ℝ)) *
          ∑ j ∈ 𝒞          4 m, (1 : ℝ) / ((j : ℝ) * 𝒜        (j : ℝ)) := by
        congr 1
        refine 𝓈              (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [𝒢             ] at hk ⊢; omega
        · intro x hx y hy hxy; omega
        · intro j hj; simp only [𝒢             ] at hj
          exact ⟨j - 1, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
    _ ≤ (12 * C / 𝒜        (n : ℝ)) * 𝒜        (𝒜        (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_k_logk_le hn) (by positivity)
    _ = (12 * C) * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) := by ring

private lemma sum_log_div_p_mul_log_sub_tendsto {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2)) :
    Tendsto (fun n : ℕ =>
        ∑ p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        , fnAux n p)
      atTop (𝓝 (𝒜        2)) := by
  have hmain_lim : Tendsto (fun n : ℕ =>
      𝒜        ((𝒜        (n : ℝ) - 𝒜        3) /
        (𝒜        (n : ℝ) - 𝒜        ((𝒥        (n - 1) : ℕ) : ℝ)))) atTop (𝓝 (𝒜        2)) := by
    have hnum : Tendsto (fun n : ℕ => 1 - 𝒜        3 / 𝒜        (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
    have hden : Tendsto (fun n : ℕ =>
        1 - 𝒜        ((𝒥        (n - 1) : ℕ) : ℝ) / 𝒜        (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_sqrt_pred_div_log
      convert this using 1; norm_num
    have hquot : Tendsto (fun n : ℕ =>
        (𝒜        (n : ℝ) - 𝒜        3) /
          (𝒜        (n : ℝ) - 𝒜        ((𝒥        (n - 1) : ℕ) : ℝ))) atTop (𝓝 2) := by
      have hdiv : Tendsto (fun n : ℕ =>
          (1 - 𝒜        3 / 𝒜        (n : ℝ)) /
            (1 - 𝒜        ((𝒥        (n - 1) : ℕ) : ℝ) / 𝒜        (n : ℝ)))
          atTop (𝓝 (1 / (1 / 2 : ℝ))) :=
        hnum.div hden (by norm_num)
      have hdiv' : Tendsto (fun n : ℕ =>
          (1 - 𝒜        3 / 𝒜        (n : ℝ)) /
            (1 - 𝒜        ((𝒥        (n - 1) : ℕ) : ℝ) / 𝒜        (n : ℝ))) atTop (𝓝 2) := by
        convert hdiv using 1; norm_num
      refine hdiv'.congr' ?_
      filter_upwards [eventually_ge_atTop 100] with n hn
      have hln0 : (𝒜        (n : ℝ)) ≠ 0 :=
        (by linarith [one_lt_log_nat (show 3 ≤ n by omega)] : (0 : ℝ) < _).ne'
      field_simp
    exact (𝓛                     (by norm_num)).tendsto.comp hquot
  suffices hdiff : Tendsto (fun n : ℕ =>
      (∑ p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        , fnAux n p) -
        𝒜        ((𝒜        (n : ℝ) - 𝒜        3) /
          (𝒜        (n : ℝ) - 𝒜        ((𝒥        (n - 1) : ℕ) : ℝ)))) atTop (𝓝 0) by
    have := hdiff.add hmain_lim
    simpa [sub_add_cancel] using this
  have hzero : Tendsto (fun n : ℕ =>
      (10 + 4 * C) / 𝒜        (n : ℝ) +
        (4 + 12 * C) * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (10 + 4 * C) / 𝒜        (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have h2 : Tendsto (fun n : ℕ =>
        (4 + 12 * C) * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_log_log_div_log_nat.const_mul (4 + 12 * C)
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop 100] with n hn
  set m := 𝒥        (n - 1)
  have hm9 : 9 ≤ m := 𝒵.mpr           (by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hgap_m : 𝒜        (n : ℝ) / 2 ≤ 𝒜        (n : ℝ) - 𝒜        (m : ℝ) :=
    log_gap_half hn le_rfl (by omega)
  have hgap_3 : 𝒜        (n : ℝ) / 2 ≤ 𝒜        (n : ℝ) - 𝒜        3 := by
    have := log_gap_half hn (show 3 ≤ m by omega) (by omega)
    norm_num at this; exact this
  rw [sum_primes_eq_sum_diff (fnAux n) m (by omega)]
  rw [sum_by_parts (fnAux n) m (by omega)]
  have hsplit_pi : ∑ k ∈ 𝒞          3 (m - 1), piR k * (fnAux n k - fnAux n (k + 1)) =
      (∑ k ∈ 𝒞          3 (m - 1), aAux k * (fnAux n k - fnAux n (k + 1))) +
        (∑ k ∈ 𝒞          3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1))) := by
    rw [← 𝒳                     ]
    refine 𝒯                rfl fun k _ => by ring
  rw [hsplit_pi]
  have hrev_sbp : ∑ k ∈ 𝒞          3 (m - 1), aAux k * (fnAux n k - fnAux n (k + 1)) =
      aAux 3 * fnAux n 3 - aAux m * fnAux n m +
        ∑ k ∈ 𝒞          4 m, (aAux k - aAux (k - 1)) * fnAux n k := by
    have hind : ∀ N : ℕ, 4 ≤ N →
        ∑ k ∈ 𝒞          3 (N - 1), aAux k * (fnAux n k - fnAux n (k + 1)) =
          aAux 3 * fnAux n 3 - aAux N * fnAux n N +
            ∑ k ∈ 𝒞          4 N, (aAux k - aAux (k - 1)) * fnAux n k := by
      intro N hN
      induction N with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le hN with h4 | hgt
        · have hr : r = 3 := by omega
          subst hr; simp; ring
        · have hr4 : 4 ≤ r := by omega
          have hsub : r + 1 - 1 = r := by omega
          have hs1 : 𝒞          3 r = insert r (𝒞          3 (r - 1)) := by
            ext x; simp only [𝒢             , 𝒾                ]; omega
          have hn1 : r ∉ 𝒞          3 (r - 1) := by simp; omega
          have hs2 : 𝒞          4 (r + 1) = insert (r + 1) (𝒞          4 r) := by
            ext x; simp only [𝒢             , 𝒾                ]; omega
          have hn2 : r + 1 ∉ 𝒞          4 r := by simp
          rw [hsub, hs1, 𝒽                 hn1, ih hr4, hs2, 𝒽                 hn2, hsub]
          ring
    exact hind m (by omega)
  rw [hrev_sbp]
  have htel_H : 𝒜        ((𝒜        (n : ℝ) - 𝒜        3) /
        (𝒜        (n : ℝ) - 𝒜        (m : ℝ))) =
      ∑ k ∈ 𝒞          4 m, (HAux n k - HAux n (k - 1)) := by
    have h1 := sum_telescope_Icc (HAux n) 3 (m - 1) (by omega)
    have hshift : ∑ k ∈ 𝒞          4 m, (HAux n k - HAux n (k - 1)) =
        ∑ k ∈ 𝒞          3 (m - 1), (HAux n (k + 1) - HAux n k) := by
      refine 𝓈              (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [𝒢             ] at hk ⊢; omega
      · intro x hx y hy hxy; simp only [𝒢             ] at hx hy; omega
      · intro k hk; simp only [𝒢             ] at hk
        exact ⟨k + 1, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [𝒢             ] at hk
        have : k - 1 + 1 = k := by omega
        rw [this]
    rw [hshift, h1]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1]
    unfold HAux
    rw [𝒶            (by linarith) (by linarith)]
    norm_num; ring
  rw [htel_H]
  have hsum_comb :
      (∑ k ∈ 𝒞          4 m, (aAux k - aAux (k - 1)) * fnAux n k) -
        ∑ k ∈ 𝒞          4 m, (HAux n k - HAux n (k - 1)) =
      (∑ k ∈ 𝒞          4 m, ((aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ)) * fnAux n k) +
        ∑ k ∈ 𝒞          4 m,
          (1 / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) - (HAux n k - HAux n (k - 1))) := by
    rw [← 𝓖                     , ← 𝒳                     ]
    refine 𝒯                rfl fun k hk => ?_
    simp only [𝒢             ] at hk
    have hlk0 : 𝒜        (k : ℝ) ≠ 0 :=
      (by linarith [one_lt_log_nat (show 3 ≤ k by omega)] : (0 : ℝ) < _).ne'
    unfold fnAux
    field_simp [hlk0]
    ring
  have hrearr :
      fnAux n 2 + (piR m * fnAux n m - piR 2 * fnAux n 3 +
        (aAux 3 * fnAux n 3 - aAux m * fnAux n m +
          ∑ k ∈ 𝒞          4 m, (aAux k - aAux (k - 1)) * fnAux n k +
          ∑ k ∈ 𝒞          3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1)))) -
        ∑ k ∈ 𝒞          4 m, (HAux n k - HAux n (k - 1)) =
      (fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m) +
        (∑ k ∈ 𝒞          4 m, ((aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ)) * fnAux n k) +
        (∑ k ∈ 𝒞          4 m,
          (1 / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) - (HAux n k - HAux n (k - 1)))) +
        (∑ k ∈ 𝒞          3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1))) := by
    linarith
  rw [𝓋               , hrearr]
  have hb1 := sec_bound_piece1 hC0 hPNT hn
  have hb2 := sec_bound_piece2 hn
  have hb3 := sec_bound_piece3 hn
  have hb4 := sec_bound_piece4 hC0 hPNT hn
  have htri1 := abs_add_le
    ((fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m) +
      (∑ k ∈ 𝒞          4 m, ((aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ)) * fnAux n k) +
      (∑ k ∈ 𝒞          4 m,
        (1 / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) - (HAux n k - HAux n (k - 1)))))
    (∑ k ∈ 𝒞          3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1)))
  have htri2 := abs_add_le
    ((fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m) +
      (∑ k ∈ 𝒞          4 m, ((aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ)) * fnAux n k))
    (∑ k ∈ 𝒞          4 m,
      (1 / ((k : ℝ) * (𝒜        (n : ℝ) - 𝒜        (k : ℝ))) - (HAux n k - HAux n (k - 1))))
  have htri3 := abs_add_le
    (fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m)
    (∑ k ∈ 𝒞          4 m, ((aAux k - aAux (k - 1)) - 1 / 𝒜        (k : ℝ)) * fnAux n k)
  have halg1 : (6 + 4 * C) / 𝒜        (n : ℝ) + 4 / 𝒜        (n : ℝ) =
      (10 + 4 * C) / 𝒜        (n : ℝ) := by ring
  have halg2 : 4 * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) +
      (12 * C) * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) =
      (4 + 12 * C) * (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) := by ring
  linarith

/-! ### Part 6: Final assembly -/

private lemma abs_floor_div_log_sub {k : ℕ} {x : ℝ} (hk : 3 ≤ k)
    (hlo : (k : ℝ) ≤ x) (hhi : x ≤ (k : ℝ) + 1) :
    |(k : ℝ) / 𝒜        (k : ℝ) - x / 𝒜        x| ≤ 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx0 : 0 < x := by linarith
  have hlk1 : (1 : ℝ) < 𝒜        (k : ℝ) := one_lt_log_nat hk
  have hlx1 : (1 : ℝ) < 𝒜        x := hlk1.trans_le (𝒱               hk0 hlo)
  have h1 : |(k : ℝ) / 𝒜        (k : ℝ) - x / 𝒜        (k : ℝ)| ≤ 1 := by
    rw [show (k : ℝ) / 𝒜        (k : ℝ) - x / 𝒜        (k : ℝ) = -(x - k) / 𝒜        (k : ℝ) by ring]
    rw [abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have h2 : |x / 𝒜        (k : ℝ) - x / 𝒜        x| ≤ 2 := by
    have heq : x / 𝒜        (k : ℝ) - x / 𝒜        x =
        x * (𝒜        x - 𝒜        (k : ℝ)) / (𝒜        (k : ℝ) * 𝒜        x) := by
      field_simp [show 𝒜        (k : ℝ) ≠ 0 by linarith, show 𝒜        x ≠ 0 by linarith]
    rw [heq]
    have hlog_sub_nonneg : 0 ≤ 𝒜        x - 𝒜        (k : ℝ) :=
      sub_nonneg.mpr (𝒱               hk0 hlo)
    have hlog_sub_le : 𝒜        x - 𝒜        (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← 𝒶            hx0.ne' hk0.ne']
      have := 𝒰                          (show 0 < x / (k : ℝ) by positivity)
      have hdiv : x / (k : ℝ) - 1 ≤ 1 / (k : ℝ) := by
        rw [show x / (k : ℝ) - 1 = (x - k) / (k : ℝ) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hk0.le
      linarith
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hx0.le hlog_sub_nonneg) (by positivity))]
    have hnum : x * (𝒜        x - 𝒜        (k : ℝ)) ≤ 2 := by
      have hx2 : x ≤ 2 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        linarith
      calc x * (𝒜        x - 𝒜        (k : ℝ))
          ≤ (2 * (k : ℝ)) * (1 / (k : ℝ)) :=
            mul_le_mul hx2 hlog_sub_le hlog_sub_nonneg (by positivity)
        _ = 2 := by field_simp
    have hden : (1 : ℝ) ≤ 𝒜        (k : ℝ) * 𝒜        x := by nlinarith
    calc x * (𝒜        x - 𝒜        (k : ℝ)) / (𝒜        (k : ℝ) * 𝒜        x)
        ≤ 2 / 1 := div_le_div₀ (by norm_num) hnum zero_lt_one hden
      _ = 2 := by ring
  calc |(k : ℝ) / 𝒜        (k : ℝ) - x / 𝒜        x|
      = |((k : ℝ) / 𝒜        (k : ℝ) - x / 𝒜        (k : ℝ)) +
          (x / 𝒜        (k : ℝ) - x / 𝒜        x)| := by ring_nf
    _ ≤ |(k : ℝ) / 𝒜        (k : ℝ) - x / 𝒜        (k : ℝ)| +
        |x / 𝒜        (k : ℝ) - x / 𝒜        x| := abs_add_le _ _
    _ ≤ 3 := by linarith

private lemma nat_le_pow_four_of_lt_succ_sq {n k : ℕ} (hk : 3 ≤ k) (h : n ≤ (k + 1) * (k + 1)) :
    n ≤ k ^ 4 := by
  have h1 : k + 1 ≤ k * k := by nlinarith
  have h2 : (k + 1) * (k + 1) ≤ (k * k) * (k * k) := 𝓔              h1 h1
  have h4 : k ^ 4 = (k * k) * (k * k) := by ring
  omega

private lemma piece_T1 {C : ℝ} (_hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2)) :
    Tendsto (fun n : ℕ => piR n / ((n : ℝ) / 𝒜        (n : ℝ))) atTop (𝓝 1) := by
  suffices h : Tendsto (fun n : ℕ => piR n / ((n : ℝ) / 𝒜        (n : ℝ)) - 1) atTop (𝓝 0) by
    simpa using h.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => C / 𝒜        (n : ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat hn]
  have hden0 : (0 : ℝ) < (n : ℝ) / 𝒜        (n : ℝ) := by positivity
  rw [𝓋               , show piR n / ((n : ℝ) / 𝒜        (n : ℝ)) - 1 =
    (piR n - (n : ℝ) / 𝒜        (n : ℝ)) / ((n : ℝ) / 𝒜        (n : ℝ)) by field_simp]
  rw [abs_div, abs_of_pos hden0]
  calc |piR n - (n : ℝ) / 𝒜        (n : ℝ)| / ((n : ℝ) / 𝒜        (n : ℝ))
      ≤ (C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2)) / ((n : ℝ) / 𝒜        (n : ℝ)) :=
        div_le_div_of_nonneg_right (hPNT n hn) hden0.le
    _ = C / 𝒜        (n : ℝ) := by field_simp

private lemma piece_T2 :
    Tendsto (fun n : ℕ => piR (𝒥        n) / ((n : ℝ) / 𝒜        (n : ℝ))) atTop (𝓝 0) := by
  have hlog_div_sqrt_nat : Tendsto (fun n : ℕ => 𝒜        (n : ℝ) / 𝒬         (n : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_sqrt.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hlog_div_sqrt_nat
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hpi_le : piR (𝒥        n) ≤ (𝒥        n : ℝ) := by
    unfold piR
    rw [primeCounting_eq_card_Icc]
    have hcard := 𝓘                     (𝒞          1 (𝒥        n)) 𝒪        
    simp only [𝓦           ] at hcard
    have : 𝒥        n + 1 - 1 = 𝒥        n := by omega
    rw [this] at hcard
    exact_mod_cast hcard
  have hsq_le : (𝒥        n : ℝ) ≤ 𝒬         (n : ℝ) := by
    rw [𝓥            (𝓍               _) hn0.le]
    have h1 : 𝒥        n * 𝒥        n ≤ n := 𝓀           n
    have h2 : 𝒥        n ^ 2 ≤ n := by rw [sq]; exact h1
    exact_mod_cast h2
  rw [𝓇                   (div_nonneg (piR_nonneg _) (by positivity))]
  calc piR (𝒥        n) / ((n : ℝ) / 𝒜        (n : ℝ))
      ≤ 𝒬         (n : ℝ) / ((n : ℝ) / 𝒜        (n : ℝ)) :=
        div_le_div_of_nonneg_right (hpi_le.trans hsq_le) (by positivity)
    _ = 𝒜        (n : ℝ) / 𝒬         (n : ℝ) := by
        have hs : 𝒬         (n : ℝ) ≠ 0 := (𝓐.mpr             hn0).ne'
        field_simp; rw [𝓑            hn0.le]

private lemma piece_T3 {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2)) :
    Tendsto (fun n : ℕ =>
      (((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card : ℝ) * piR (𝒥        n) /
        ((n : ℝ) / 𝒜        (n : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => (16 * (1 + C) ^ 2) / 𝒜        (n : ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
  filter_upwards [eventually_ge_atTop 100] with n hn
  set s := 𝒥        n with hs_def
  have hs9 : 9 ≤ s := 𝒵.mpr           (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hcard_le : (((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card : ℝ) ≤ piR s := by
    unfold piR
    rw [← primeCounting_eq_card_Icc]
    exact_mod_cast 𝓁                          (𝓒                (𝒿          n 1))
  have hlog_s : 𝒜        (n : ℝ) / 4 ≤ 𝒜        (s : ℝ) := by
    have hs4 : (n : ℝ) ≤ (s : ℝ) ^ 4 := by
      have hlt : n < (s + 1) * (s + 1) := by rw [hs_def]; exact 𝓌                n
      exact_mod_cast nat_le_pow_four_of_lt_succ_sq (by omega) hlt.le
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have : 𝒜        (n : ℝ) ≤ 4 * 𝒜        (s : ℝ) := by
      calc 𝒜        (n : ℝ) ≤ 𝒜        ((s : ℝ) ^ 4) := 𝒱               hn0 hs4
        _ = 4 * 𝒜        (s : ℝ) := by rw [𝒹           ]; ring
    linarith
  have hpi_s : piR s ≤ 4 * (1 + C) * (s : ℝ) / 𝒜        (n : ℝ) := by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hls1 : (1 : ℝ) < 𝒜        (s : ℝ) := one_lt_log_nat (by omega)
    have hup := (abs_le.mp (hPNT s (by omega))).2
    have hsq : (s : ℝ) / (𝒜        (s : ℝ)) ^ 2 ≤ (s : ℝ) / 𝒜        (s : ℝ) := by
      apply div_le_div_of_nonneg_left hs0.le (by linarith); nlinarith
    have h1 : piR s ≤ (1 + C) * ((s : ℝ) / 𝒜        (s : ℝ)) := by nlinarith
    calc piR s ≤ (1 + C) * ((s : ℝ) / 𝒜        (s : ℝ)) := h1
      _ ≤ (1 + C) * ((s : ℝ) / (𝒜        (n : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs0.le (by positivity) hlog_s) (by positivity)
      _ = 4 * (1 + C) * (s : ℝ) / 𝒜        (n : ℝ) := by ring
  have hss : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
    have : s * s ≤ n := by rw [hs_def]; exact 𝓀           n
    exact_mod_cast this
  rw [𝓇                   (div_nonneg (mul_nonneg (𝓍               _) (piR_nonneg _)) (by positivity))]
  calc (((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card : ℝ) * piR s /
          ((n : ℝ) / 𝒜        (n : ℝ))
      ≤ (piR s * piR s) / ((n : ℝ) / 𝒜        (n : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le (piR_nonneg _)) (by positivity)
    _ ≤ ((4 * (1 + C) * (s : ℝ) / 𝒜        (n : ℝ)) * (4 * (1 + C) * (s : ℝ) / 𝒜        (n : ℝ))) /
          ((n : ℝ) / 𝒜        (n : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul hpi_s hpi_s (piR_nonneg _) (by positivity)) (by positivity)
    _ = (16 * (1 + C) ^ 2) * ((s : ℝ) * (s : ℝ) / (n : ℝ)) / 𝒜        (n : ℝ) := by field_simp; ring
    _ ≤ (16 * (1 + C) ^ 2) * 1 / 𝒜        (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hln0.le
        exact mul_le_mul_of_nonneg_left ((div_le_one hn0).mpr hss) (by positivity)
    _ = 16 * (1 + C) ^ 2 / 𝒜        (n : ℝ) := by ring

private lemma piece_T4_term {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2))
    {n p : ℕ} (hn : 100 ≤ n) (hp : p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        ) :
    |piR (n / p) - (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ)))| ≤
      16 * C * (n : ℝ) / ((p : ℝ) * (𝒜        (n : ℝ)) ^ 2) + 3 := by
  set m := 𝒥        (n - 1) with hm_def
  have hm9 : 9 ≤ m := 𝒵.mpr           (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  simp only [𝒦                , 𝒢             ] at hp
  have hp_pos : 0 < p := hp.2.pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp_pos
  set k := n / p
  have hkm : m ≤ k := by
    rw [𝒴                     hp_pos]
    have hpm : p ≤ m := hp.1.2
    have hmm : m * m ≤ n := by rw [hm_def]; exact (𝓀           (n - 1)).trans (𝒿          n 1)
    nlinarith
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx_lo : (k : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp0]
    exact_mod_cast Nat.div_mul_le_self n p
  have hx_hi : (n : ℝ) / (p : ℝ) ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hp0]
    have hlt : n < (n / p + 1) * p := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp_pos
      nlinarith
    exact_mod_cast hlt.le
  have hlog_k : 𝒜        (n : ℝ) / 4 ≤ 𝒜        (k : ℝ) := by
    have hk4 : (n : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hlt : n - 1 < (m + 1) * (m + 1) := by rw [hm_def]; exact 𝓌                (n - 1)
      have hle_m : n ≤ (m + 1) * (m + 1) := by omega
      have hle_k : n ≤ (k + 1) * (k + 1) := hle_m.trans (𝓔              (by omega) (by omega))
      exact_mod_cast nat_le_pow_four_of_lt_succ_sq hk3 hle_k
    have : 𝒜        (n : ℝ) ≤ 4 * 𝒜        (k : ℝ) := by
      calc 𝒜        (n : ℝ) ≤ 𝒜        ((k : ℝ) ^ 4) := 𝒱               hn0 hk4
        _ = 4 * 𝒜        (k : ℝ) := by rw [𝒹           ]; ring
    linarith
  have h1 : |piR k - (k : ℝ) / 𝒜        (k : ℝ)| ≤
      16 * C * (n : ℝ) / ((p : ℝ) * (𝒜        (n : ℝ)) ^ 2) := by
    calc |piR k - (k : ℝ) / 𝒜        (k : ℝ)|
        ≤ C * ((k : ℝ) / (𝒜        (k : ℝ)) ^ 2) := hPNT k hk3
      _ ≤ C * (((n : ℝ) / (p : ℝ)) / (𝒜        (n : ℝ) / 4) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          apply div_le_div₀ (by positivity) hx_lo (by positivity)
          exact pow_le_pow_left₀ (by positivity) hlog_k 2
      _ = 16 * C * (n : ℝ) / ((p : ℝ) * (𝒜        (n : ℝ)) ^ 2) := by ring
  have h2 : |(k : ℝ) / 𝒜        (k : ℝ) - ((n : ℝ) / (p : ℝ)) / 𝒜        ((n : ℝ) / (p : ℝ))| ≤ 3 :=
    abs_floor_div_log_sub hk3 hx_lo hx_hi
  have hrew : (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ))) =
      ((n : ℝ) / (p : ℝ)) / 𝒜        ((n : ℝ) / (p : ℝ)) := by ring
  rw [hrew]
  calc |piR k - ((n : ℝ) / (p : ℝ)) / 𝒜        ((n : ℝ) / (p : ℝ))|
      = |(piR k - (k : ℝ) / 𝒜        (k : ℝ)) +
          ((k : ℝ) / 𝒜        (k : ℝ) - ((n : ℝ) / (p : ℝ)) / 𝒜        ((n : ℝ) / (p : ℝ)))| := by ring_nf
    _ ≤ |piR k - (k : ℝ) / 𝒜        (k : ℝ)| +
        |(k : ℝ) / 𝒜        (k : ℝ) - ((n : ℝ) / (p : ℝ)) / 𝒜        ((n : ℝ) / (p : ℝ))| := abs_add_le _ _
    _ ≤ 16 * C * (n : ℝ) / ((p : ℝ) * (𝒜        (n : ℝ)) ^ 2) + 3 := add_le_add h1 h2

private lemma piece_T4_split (C x L : ℝ) (m : ℕ) :
    ∑ p ∈ (𝒞          1 m).filter 𝒪        , (16 * C * x / ((p : ℝ) * L ^ 2) + 3) =
      (16 * C * x / L ^ 2) * Sinv m + 3 * (((𝒞          1 m).filter 𝒪        ).card : ℝ) := by
  rw [𝒳                     , 𝓊               , nsmul_eq_mul, mul_comm _ (3 : ℝ)]
  congr 1
  unfold Sinv
  rw [𝓎             ]
  refine 𝒯                rfl fun p _ => ?_
  rw [div_mul_div_comm, mul_one, mul_comm (L ^ 2)]

private lemma piece_T4_alg (C x L S : ℝ) (hx : 0 < x) (hL : L ≠ 0) :
    ((16 * C * x / L ^ 2) * S + 3 * 𝒬         x) / (x / L) =
      16 * C * (S / L) + 3 * (L / 𝒬         x) := by
  have hs : 𝒬         x ≠ 0 := (𝓐.mpr             hx).ne'
  rw [add_div]
  congr 1
  · field_simp [hx.ne', hL]
  · calc 3 * 𝒬         x / (x / L)
        = 3 * 𝒬         x * L / x := by rw [div_div_eq_mul_div]
      _ = 3 * 𝒬         x * L / (𝒬         x * 𝒬         x) := by rw [𝓮                  hx.le]
      _ = 3 * (L / 𝒬         x) := by field_simp [hs]

private lemma piece_T4 {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2))
    (hSinv_div_log : Tendsto (fun n : ℕ => Sinv (𝒥        (n - 1)) / 𝒜        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (∑ p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        ,
        (piR (n / p) - (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ))))) /
        ((n : ℝ) / 𝒜        (n : ℝ))) atTop (𝓝 0) := by
  have hlog_div_sqrt_nat : Tendsto (fun n : ℕ => 𝒜        (n : ℝ) / 𝒬         (n : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_sqrt.comp tendsto_natCast_atTop_atTop
  have hbound_lim : Tendsto (fun n : ℕ =>
      16 * C * (Sinv (𝒥        (n - 1)) / 𝒜        (n : ℝ)) +
        3 * (𝒜        (n : ℝ) / 𝒬         (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 16 * C * (Sinv (𝒥        (n - 1)) / 𝒜        (n : ℝ))) atTop (𝓝 0) := by
      simpa using hSinv_div_log.const_mul (16 * C)
    have h2 : Tendsto (fun n : ℕ => 3 * (𝒜        (n : ℝ) / 𝒬         (n : ℝ))) atTop (𝓝 0) := by
      simpa using hlog_div_sqrt_nat.const_mul 3
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [eventually_ge_atTop 100] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hden0 : (0 : ℝ) < (n : ℝ) / 𝒜        (n : ℝ) := by positivity
  rw [𝓋               , abs_div, abs_of_pos hden0]
  have hsum_le :
      |∑ p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        ,
          (piR (n / p) - (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ))))| ≤
        (16 * C * (n : ℝ) / (𝒜        (n : ℝ)) ^ 2) * Sinv (𝒥        (n - 1)) +
          3 * (((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card : ℝ) := by
    rw [← piece_T4_split C (n : ℝ) (𝒜        (n : ℝ)) (𝒥        (n - 1))]
    exact (𝓂                         _ _).trans
      (𝒻                 fun p hp => piece_T4_term hC0 hPNT hn hp)
  have hPcard : (((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card : ℝ) ≤ 𝒬         (n : ℝ) := by
    have h1 : ((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card ≤ 𝒥        (n - 1) := by
      have hfl := 𝓘                     (𝒞          1 (𝒥        (n - 1))) 𝒪        
      simp only [𝓦           ] at hfl; omega
    have h2 : (𝒥        (n - 1) : ℝ) ≤ 𝒬         (n : ℝ) := by
      rw [𝓥            (𝓍               _) hn0.le]
      have hm_le : 𝒥        (n - 1) * 𝒥        (n - 1) ≤ n :=
        (𝓀           (n - 1)).trans (𝒿          n 1)
      have hm_sq : 𝒥        (n - 1) ^ 2 ≤ n := by rw [sq]; exact hm_le
      exact_mod_cast hm_sq
    exact (by exact_mod_cast h1 : (((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card : ℝ) ≤ _).trans h2
  calc |∑ p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        ,
          (piR (n / p) - (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ))))| /
          ((n : ℝ) / 𝒜        (n : ℝ))
      ≤ ((16 * C * (n : ℝ) / (𝒜        (n : ℝ)) ^ 2) * Sinv (𝒥        (n - 1)) +
          3 * (((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card : ℝ)) /
          ((n : ℝ) / 𝒜        (n : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le hden0.le
    _ ≤ ((16 * C * (n : ℝ) / (𝒜        (n : ℝ)) ^ 2) * Sinv (𝒥        (n - 1)) + 3 * 𝒬         (n : ℝ)) /
          ((n : ℝ) / 𝒜        (n : ℝ)) :=
        div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPcard (by norm_num))) hden0.le
    _ = 16 * C * (Sinv (𝒥        (n - 1)) / 𝒜        (n : ℝ)) + 3 * (𝒜        (n : ℝ) / 𝒬         (n : ℝ)) :=
        piece_T4_alg C (n : ℝ) (𝒜        (n : ℝ)) (Sinv (𝒥        (n - 1))) hn0 hln0.ne'

private lemma solve_H1 : OMA.R_erdos_796_R1_H3_R1.H1 := by
  rintro ⟨C0, hPNT0⟩
  set C := max C0 1 with hC_def
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right C0 1)
  have hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / 𝒜        (n : ℝ)| ≤ C * ((n : ℝ) / (𝒜        (n : ℝ)) ^ 2) := by
    intro n hn
    refine (hPNT0 n hn).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left C0 1) (by positivity)
  obtain ⟨M, hM⟩ := mertens_from_pnt hC0 hPNT
  refine ⟨M, ?_⟩
  have hT1 := piece_T1 hC0 hPNT
  have hT2 := piece_T2
  have hT3 := piece_T3 hC0 hPNT
  have hT5 : Tendsto (fun n : ℕ => Sinv (𝒥        (n - 1)) - 𝒜        (𝒜        (n : ℝ)))
      atTop (𝓝 (M - 𝒜        2)) := by
    have hM_comp : Tendsto (fun n : ℕ =>
        Sinv (𝒥        (n - 1)) - 𝒜        (𝒜        ((𝒥        (n - 1) : ℕ) : ℝ)))
        atTop (𝓝 M) := hM.comp tendsto_sqrt_pred_atTop
    have hlog_ratio : Tendsto (fun n : ℕ =>
        𝒜        (𝒜        ((𝒥        (n - 1) : ℕ) : ℝ) / 𝒜        (n : ℝ)))
        atTop (𝓝 (𝒜        (1 / 2 : ℝ))) :=
      (𝓛                     (by norm_num)).tendsto.comp tendsto_log_sqrt_pred_div_log
    have hlog_half : 𝒜        (1 / 2 : ℝ) = -𝒜        2 := by rw [one_div, 𝓲           ]
    rw [hlog_half] at hlog_ratio
    have hsum : Tendsto (fun n : ℕ =>
        (Sinv (𝒥        (n - 1)) - 𝒜        (𝒜        ((𝒥        (n - 1) : ℕ) : ℝ))) +
          𝒜        (𝒜        ((𝒥        (n - 1) : ℕ) : ℝ) / 𝒜        (n : ℝ)))
        atTop (𝓝 (M - 𝒜        2)) := by
      simpa [sub_eq_add_neg] using hM_comp.add hlog_ratio
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 100] with n hn
    have hlm0 : 0 < 𝒜        ((𝒥        (n - 1) : ℕ) : ℝ) := by
      linarith [one_lt_log_nat (show 3 ≤ 𝒥        (n - 1) from 𝒵.mpr           (by omega))]
    have hln0 : 0 < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
    rw [𝒶            hlm0.ne' hln0.ne']
    ring
  have hSinv_div_log : Tendsto (fun n : ℕ => Sinv (𝒥        (n - 1)) / 𝒜        (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        (Sinv (𝒥        (n - 1)) - 𝒜        (𝒜        (n : ℝ))) / 𝒜        (n : ℝ)) atTop (𝓝 0) :=
      hT5.div_atTop tendsto_log_nat_atTop
    have h2 := h1.add tendsto_log_log_div_log_nat
    simp only [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 10] with n hn
    have hln0 : 𝒜        (n : ℝ) ≠ 0 :=
      (by linarith [one_lt_log_nat (show 3 ≤ n by omega)] : (0 : ℝ) < _).ne'
    field_simp; ring
  have hT4 := piece_T4 hC0 hPNT hSinv_div_log
  have hT6 := sum_log_div_p_mul_log_sub_tendsto hC0 hPNT
  have hall : Tendsto (fun n : ℕ =>
      piR n / ((n : ℝ) / 𝒜        (n : ℝ)) -
      piR (𝒥        n) / ((n : ℝ) / 𝒜        (n : ℝ)) -
      (((𝒞          1 (𝒥        (n - 1))).filter 𝒪        ).card : ℝ) * piR (𝒥        n) /
        ((n : ℝ) / 𝒜        (n : ℝ)) +
      (∑ p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        ,
        (piR (n / p) - (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ))))) /
        ((n : ℝ) / 𝒜        (n : ℝ)) +
      (Sinv (𝒥        (n - 1)) - 𝒜        (𝒜        (n : ℝ))) +
      ∑ p ∈ (𝒞          1 (𝒥        (n - 1))).filter 𝒪        , fnAux n p)
      atTop (𝓝 (1 + M)) := by
    have h := ((((hT1.sub hT2).sub hT3).add hT4).add hT5).add hT6
    convert h using 1
    ring
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 100] with n hn
  change _ = ((Bfun n : ℝ) - 𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ) * (n : ℝ)) /
      ((n : ℝ) / 𝒜        (n : ℝ))
  rw [Bfun_exact n (by omega)]
  set m := 𝒥        (n - 1)
  set P := (𝒞          1 m).filter 𝒪        
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < 𝒜        (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hmain_sum :
      (∑ p ∈ P, (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ)))) / ((n : ℝ) / 𝒜        (n : ℝ)) =
        Sinv m + ∑ p ∈ P, fnAux n p := by
    unfold Sinv fnAux
    rw [𝓧             , ← 𝒳                     ]
    refine 𝒯                rfl fun p hp => ?_
    simp only [𝒦                , 𝒢             ] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hgap_p := log_gap_half hn hp.1.2 hp.1.1
    have hsub_pos : 0 < 𝒜        (n : ℝ) - 𝒜        (p : ℝ) := by linarith
    rw [𝒶            hn0.ne' hp0.ne']
    field_simp [hsub_pos.ne']
    ring
  have hB_split :
      ∑ p ∈ P, (piR (n / p) - piR (𝒥        n)) =
        (∑ p ∈ P, (piR (n / p) - (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ))))) +
        (∑ p ∈ P, (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ)))) -
        (P.card : ℝ) * piR (𝒥        n) := by
    rw [𝓖                     , 𝓊               , nsmul_eq_mul]
    rw [← 𝒳                     ]
    congr 1
    refine 𝒯                rfl fun p _ => by ring
  rw [hB_split]
  have hloglog : (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ) * (n : ℝ)) /
      ((n : ℝ) / 𝒜        (n : ℝ)) = 𝒜        (𝒜        (n : ℝ)) := by
    field_simp
  have hadd_div :
      (piR n - piR (𝒥        n) +
        ((∑ p ∈ P, (piR (n / p) - (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ))))) +
          (∑ p ∈ P, (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ)))) -
          (P.card : ℝ) * piR (𝒥        n)) -
        𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ) * (n : ℝ)) / ((n : ℝ) / 𝒜        (n : ℝ)) =
      piR n / ((n : ℝ) / 𝒜        (n : ℝ)) -
      piR (𝒥        n) / ((n : ℝ) / 𝒜        (n : ℝ)) -
      (P.card : ℝ) * piR (𝒥        n) / ((n : ℝ) / 𝒜        (n : ℝ)) +
      (∑ p ∈ P, (piR (n / p) - (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ))))) /
        ((n : ℝ) / 𝒜        (n : ℝ)) +
      (∑ p ∈ P, (n : ℝ) / ((p : ℝ) * 𝒜        ((n : ℝ) / (p : ℝ)))) / ((n : ℝ) / 𝒜        (n : ℝ)) -
      (𝒜        (𝒜        (n : ℝ)) / 𝒜        (n : ℝ) * (n : ℝ)) / ((n : ℝ) / 𝒜        (n : ℝ)) := by
    ring
  rw [hadd_div, hmain_sum, hloglog]
  ring

end OMA.Erdos796R1H3R1H1

theorem OMA.solution : OMA.R_erdos_796_R1_H3_R1.H1 :=
  OMA.Erdos796R1H3R1H1.solve_H1
