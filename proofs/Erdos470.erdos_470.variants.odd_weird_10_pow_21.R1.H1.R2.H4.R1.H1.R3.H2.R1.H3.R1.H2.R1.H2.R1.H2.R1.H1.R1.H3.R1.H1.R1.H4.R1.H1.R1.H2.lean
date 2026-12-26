import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-115 `H2` Closure (100% Symbolic)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2`:
`closes [(3, 2, true), (5, 2, false), (23, 1, false), (41, 1, false), (43, 1, false)] 115 5 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main 71fb7fd5b673`, blob `9f22950dbfae6975e58c57ab33c1bb33343e80ba`).
- Adapts certified interval-seed lifting (`subsetSumIvs`, `cover_mul_prime_pow_sym`,
  `cover_mul_fixed_pow_sym`) and modular/box excess exclusion from earlier accepted
  Erdős #470 proofs (cutoff-81 / cutoff-83 / cutoff-129).
-/

namespace Erdos470Cutoff115H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Divisor-sum arithmetic and unconditional prefix/tail bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have h1 : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    rw [h1, add_mul]
    have h2 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have : p - 1 + 1 = p := by omega
      calc p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * (p - 1 + 1) := by ring
        _ = p ^ (k + 1) * p := by rw [this]
        _ = p ^ (k + 1 + 1) := by rw [← pow_succ]
    omega

private lemma sigmaPE_ratio_le {p lo : ℕ} (hlo : 2 ≤ lo) (hle : lo ≤ p) (e : ℕ) :
    sigmaPE p e * (lo - 1) < p ^ e * lo := by
  have hp : 2 ≤ p := le_trans hlo hle
  have h1 : sigmaPE p e * (p - 1) < p ^ e * p := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt hp e
  have h2 : sigmaPE p e * (p - 1) * (lo - 1) < p ^ e * p * (lo - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (lo - 1) ≤ (p - 1) * lo := by
    have hpl : p * (lo - 1) + p = p * lo := by
      calc p * (lo - 1) + p = p * (lo - 1 + 1) := by ring
        _ = p * lo := by rw [show lo - 1 + 1 = lo by omega]
    have hlp : (p - 1) * lo + lo = p * lo := by
      calc (p - 1) * lo + lo = (p - 1 + 1) * lo := by ring
        _ = p * lo := by rw [show p - 1 + 1 = p by omega]
    omega
  have h4 : p ^ e * p * (lo - 1) ≤ p ^ e * lo * (p - 1) := by
    have := Nat.mul_le_mul_left (p ^ e) h3
    calc p ^ e * p * (lo - 1) = p ^ e * (p * (lo - 1)) := by ring
      _ ≤ p ^ e * ((p - 1) * lo) := this
      _ = p ^ e * lo * (p - 1) := by ring
  have h5 : sigmaPE p e * (lo - 1) * (p - 1) < p ^ e * lo * (p - 1) := by
    calc sigmaPE p e * (lo - 1) * (p - 1) = sigmaPE p e * (p - 1) * (lo - 1) := by ring
      _ < p ^ e * p * (lo - 1) := h2
      _ ≤ p ^ e * lo * (p - 1) := h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sigmaPE_eq_sum_divisors {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    change (∑ x ∈ Finset.range (k + 1), p ^ x) + p ^ (k + 1) = sigmaPE p k + p ^ (k + 1)
    rw [ih]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma coprime_list_prod_right {p : ℕ} :
    ∀ (l : List ℕ), (∀ x ∈ l, Nat.Coprime p x) → Nat.Coprime p l.prod
  | [], _ => Nat.coprime_one_right p
  | x :: xs, h =>
    Nat.Coprime.mul_right (h x (List.mem_cons_self ..))
      (coprime_list_prod_right xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private lemma sum_divisors_eq_prod_sigmaPE :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, x.1.Prime) →
      l.Pairwise (fun x y => x.1 < y.1) →
      ∑ d ∈ (Nat.divisors (l.map fun x => x.1 ^ x.2).prod), d =
        (l.map fun x => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hpr, hpw => by
    have hp : p.Prime := hpr (p, e) (List.mem_cons_self ..)
    have htl_pr : ∀ x ∈ tl, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hlt : ∀ x ∈ tl, p < x.1 := hpw_cons.1
    have hcop : Nat.Coprime (p ^ e) (tl.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, f⟩, hqf, rfl⟩
      apply Nat.Coprime.pow_right
      have hq : q.Prime := htl_pr (q, f) hqf
      have hne : p ≠ q := ne_of_lt (hlt (q, f) hqf)
      exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd))
    simp only [List.map_cons, List.prod_cons]
    rw [sum_divisors_mul_coprime hcop, sigmaPE_eq_sum_divisors hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_pr hpw_cons.2]


private lemma pow_le_sigmaPE (p : ℕ) : ∀ e : ℕ, p ^ e ≤ sigmaPE p e
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    change p ^ (e + 1) ≤ sigmaPE p e + p ^ (e + 1)
    omega

private lemma pow_mul_succ_le_sigmaPE_mul {p a u : ℕ} (ha : 1 ≤ a) (hpu : p ≤ u) :
    p ^ a * (u + 1) ≤ sigmaPE p a * u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hge : p ^ k + p ^ (k + 1) ≤ sigmaPE p (k + 1) := by
    have hk := pow_le_sigmaPE p k
    change p ^ k + p ^ (k + 1) ≤ sigmaPE p k + p ^ (k + 1)
    omega
  have h1 : p ^ (k + 1) * (u + 1) ≤ (p ^ k + p ^ (k + 1)) * u := by
    have hp : p ^ k * p ≤ p ^ k * u := Nat.mul_le_mul_left (p ^ k) hpu
    have hpow : p ^ (k + 1) = p ^ k * p := pow_succ p k
    calc p ^ (k + 1) * (u + 1)
        = p ^ (k + 1) * u + p ^ (k + 1) := by ring
      _ = p ^ (k + 1) * u + p ^ k * p := by rw [hpow]
      _ ≤ p ^ (k + 1) * u + p ^ k * u := by omega
      _ = (p ^ k + p ^ (k + 1)) * u := by ring
  exact le_trans h1 (Nat.mul_le_mul_right u hge)

private lemma prime_ge_127 {p : ℕ} (h115 : 115 ≤ p) (hp : p.Prime) (hodd : Odd p) : 127 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 57 ∨ m = 58 ∨ m = 59 ∨ m = 60 ∨ m = 61 ∨ m = 62 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_131 {p : ℕ} (h129 : 129 ≤ p) (hp : p.Prime) (hodd : Odd p) : 131 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 64 := by omega
  subst hm; norm_num at hp

private lemma prime_ge_137 {p : ℕ} (h133 : 133 ≤ p) (hp : p.Prime) (hodd : Odd p) : 137 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 66 ∨ m = 67 := by omega
  rcases hm with rfl | rfl <;> norm_num at hp

private lemma prime_ge_149 {p : ℕ} (h141 : 141 ≤ p) (hp : p.Prime) (hodd : Odd p) : 149 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 70 ∨ m = 71 ∨ m = 72 ∨ m = 73 := by omega
  rcases hm with rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma sigma_B_lt (e5 e23 e41 e43 : ℕ) :
    266112 * (13 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43) <
      527137 * (9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43) := by
  have h5 : sigmaPE 5 e5 * 4 < 5 ^ e5 * 5 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 5) (by omega) e5
  have h23 : sigmaPE 23 e23 * 22 < 23 ^ e23 * 23 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 23) (by omega) e23
  have h41 : sigmaPE 41 e41 * 40 < 41 ^ e41 * 41 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 41) (by omega) e41
  have h43 : sigmaPE 43 e43 * 42 < 43 ^ e43 * 43 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 43) (by omega) e43
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5 h23) h41) h43
  have hscale := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 13 * 9)
  have hL : 5 * (266112 * (13 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43)) =
      13 * 9 * (sigmaPE 5 e5 * 4 * (sigmaPE 23 e23 * 22) * (sigmaPE 41 e41 * 40) * (sigmaPE 43 e43 * 42)) := by ring
  have hR : 5 * (527137 * (9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43)) =
      13 * 9 * (5 ^ e5 * 5 * (23 ^ e23 * 23) * (41 ^ e41 * 41) * (43 ^ e43 * 43)) := by ring
  rw [← hL, ← hR] at hscale
  exact Nat.lt_of_mul_lt_mul_left hscale

private lemma sigma_n_lt_21_10 {e5 e23 e41 e43 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 127 ≤ p1) (hp2 : 131 ≤ p2) (hp3 : 137 ≤ p3) (hp4 : 139 ≤ p4) (hp5 : 149 ≤ p5) :
    10 * (13 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) <
      21 * (9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have hB := sigma_B_lt e5 e23 e41 e43
  have h1 := sigmaPE_ratio_le (p := p1) (lo := 127) (by omega) hp1 a1
  have h2 := sigmaPE_ratio_le (p := p2) (lo := 131) (by omega) hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := 137) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := 139) (by omega) hp4 a4
  have h5 := sigmaPE_ratio_le (p := p5) (lo := 149) (by omega) hp5 a5
  have h1' : sigmaPE p1 a1 * 126 < p1 ^ a1 * 127 := by simpa using h1
  have h2' : sigmaPE p2 a2 * 130 < p2 ^ a2 * 131 := by simpa using h2
  have h3' : sigmaPE p3 a3 * 136 < p3 ^ a3 * 137 := by simpa using h3
  have h4' : sigmaPE p4 a4 * 138 < p4 ^ a4 * 139 := by simpa using h4
  have h5' : sigmaPE p5 a5 * 148 < p5 ^ a5 * 149 := by simpa using h5
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hB h1') h2') h3') h4') h5'
  have hconst : 10 * (527137 * 127 * 131 * 137 * 139 * 149) ≤
      21 * (266112 * 126 * 130 * 136 * 138 * 148) := by decide
  set B := 9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43
  set sB := 13 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43
  set N := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set S := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hA : (266112 * 126 * 130 * 136 * 138 * 148) * (10 * S) <
      (527137 * 127 * 131 * 137 * 139 * 149) * (10 * N) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 10)
    calc (266112 * 126 * 130 * 136 * 138 * 148) * (10 * S)
        = 10 * (266112 * sB * (sigmaPE p1 a1 * 126) * (sigmaPE p2 a2 * 130) *
            (sigmaPE p3 a3 * 136) * (sigmaPE p4 a4 * 138) * (sigmaPE p5 a5 * 148)) := by ring
      _ < 10 * (527137 * B * (p1 ^ a1 * 127) * (p2 ^ a2 * 131) *
            (p3 ^ a3 * 137) * (p4 ^ a4 * 139) * (p5 ^ a5 * 149)) := hmul
      _ = (527137 * 127 * 131 * 137 * 139 * 149) * (10 * N) := by ring
  have hB' : (527137 * 127 * 131 * 137 * 139 * 149) * (10 * N) ≤
      (266112 * 126 * 130 * 136 * 138 * 148) * (21 * N) := by
    have := Nat.mul_le_mul_right N hconst
    calc (527137 * 127 * 131 * 137 * 139 * 149) * (10 * N)
        = (10 * (527137 * 127 * 131 * 137 * 139 * 149)) * N := by ring
      _ ≤ (21 * (266112 * 126 * 130 * 136 * 138 * 148)) * N := this
      _ = (266112 * 126 * 130 * 136 * 138 * 148) * (21 * N) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hA hB')

/- ### Part 2: Certified interval seeds (`9 * 5^e5 * 23`, `T23`) and symmetric lifting -/

private lemma pseudoperfect_of_complement {n Δ : ℕ} (hn : 0 < n)
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors) (hsum : ∑ d ∈ T, d = Δ) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h1 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h2 : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if iv.2 + 1 < a then iv :: (a, b) :: rest
    else if b + 1 < iv.1 then (a, b) :: pushIv iv rest
    else pushIv (min iv.1 a, max iv.2 b) rest

private def mergeIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | iv :: rest, acc => mergeIvs rest (pushIv iv acc)

private def stepIvs (ivs : List (ℕ × ℕ)) (d : ℕ) : List (ℕ × ℕ) :=
  mergeIvs (ivs.map fun (a, b) => (a + d, b + d)) ivs

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  induction acc generalizing iv with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj; exact hiv t ht1 ht2
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    have hab : ∀ t, a ≤ t → t ≤ b → ∃ T ⊆ S, ∑ d ∈ T, d = t := hacc (a, b) (List.mem_cons_self ..)
    have hrest : ValidIvs S rest := fun j hj => hacc j (List.mem_cons_of_mem _ hj)
    unfold pushIv
    split_ifs with h1 h2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hiv t ht1 ht2
      · exact hacc j hj' t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hab t ht1 ht2
      · exact ih hiv hrest j hj' t ht1 ht2
    · apply ih _ hrest
      intro t ht1 ht2
      by_cases hle : t ≤ iv.2
      · by_cases hge : iv.1 ≤ t
        · exact hiv t hge hle
        · exact hab t (by omega) (by omega)
      · exact hab t (by omega) (by omega)

private lemma validIvs_mergeIvs {S : Finset ℕ} :
    ∀ {xs acc : List (ℕ × ℕ)}, ValidIvs S xs → ValidIvs S acc → ValidIvs S (mergeIvs xs acc)
  | [], _, _, hacc => hacc
  | iv :: rest, _acc, hxs, hacc =>
    validIvs_mergeIvs (xs := rest)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hxs iv (List.mem_cons_self ..)) hacc)

private lemma validIvs_stepIvs {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {d : ℕ}
    (hd : d ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert d S) (stepIvs ivs d) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    rcases List.mem_map.mp hj with ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at ht1 ht2
    have ht_sub : a ≤ t - d ∧ t - d ≤ b := by omega
    obtain ⟨T, hT, hsum⟩ := h (a, b) hab (t - d) ht_sub.1 ht_sub.2
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    have hdT : d ∉ T := fun hm => hd (hT hm)
    rw [Finset.sum_insert hdT, hsum]; omega
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hsum⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert d S), hsum⟩

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs :
    ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def checkSeed (B sumB lo hi : ℕ) (L : List ℕ) : Bool :=
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (B % d = 0) && decide (d < B)) &&
  decide (L.sum = sumB) &&
  ivs.any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private lemma seed_sound {B sumB lo hi : ℕ} {L : List ℕ} (h : checkSeed B sumB lo hi L = true) :
    (∀ d ∈ L.toFinset, d ∣ B ∧ d < B) ∧
    ∑ d ∈ L.toFinset, d = sumB ∧
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  simp only [checkSeed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnd_b, hdvd_b⟩, hsum_eq⟩, ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩⟩
  have hnd : L.Nodup := nodup_of_nodupBool hnd_b
  have hvalid := validIvs_subsetSumIvs L hnd
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hmem : d ∈ L := List.mem_toFinset.mp hd
    have hpair := hdvd_b d hmem
    exact ⟨Nat.dvd_of_mod_eq_zero hpair.1, hpair.2⟩
  · rw [List.sum_toFinset _ hnd]; simpa using hsum_eq
  · intro t ht1 ht2
    exact hvalid iv hiv_mem t (le_trans hiv_lo ht1) (le_trans ht2 hiv_hi)


private def divsSeed2 : List ℕ :=
[1725, 1035, 575, 345, 225, 207, 115, 75, 69, 45, 25, 23,
  15, 9, 5, 3, 1]

private def divsSeed3 : List ℕ :=
[8625, 5175, 2875, 1725, 1125, 1035, 575, 375, 345, 225, 207, 125,
  115, 75, 69, 45, 25, 23, 15, 9, 5, 3, 1]

private def divsSeed4 : List ℕ :=
[43125, 25875, 14375, 8625, 5625, 5175, 2875, 1875, 1725, 1125, 1035, 625,
  575, 375, 345, 225, 207, 125, 115, 75, 69, 45, 25, 23,
  15, 9, 5, 3, 1]

private def divsSeed5 : List ℕ :=
[215625, 129375, 71875, 43125, 28125, 25875, 14375, 9375, 8625, 5625, 5175, 3125,
  2875, 1875, 1725, 1125, 1035, 625, 575, 375, 345, 225, 207, 125,
  115, 75, 69, 45, 25, 23, 15, 9, 5, 3, 1]

private def divsSeed6 : List ℕ :=
[1078125, 646875, 359375, 215625, 140625, 129375, 71875, 46875, 43125, 28125, 25875, 15625,
  14375, 9375, 8625, 5625, 5175, 3125, 2875, 1875, 1725, 1125, 1035, 625,
  575, 375, 345, 225, 207, 125, 115, 75, 69, 45, 25, 23,
  15, 9, 5, 3, 1]

private def divsT23 : List ℕ :=
[215, 205, 129, 123, 75, 45, 43, 41, 25, 15, 9, 5, 3, 1]

private lemma seed2_ok : checkSeed 5175 4497 37 4460 divsSeed2 = true := by decide +kernel
private lemma seed3_ok : checkSeed 25875 22797 37 22760 divsSeed3 = true := by decide +kernel
private lemma seed4_ok : checkSeed 129375 114297 37 114260 divsSeed4 = true := by decide +kernel
private lemma seed5_ok : checkSeed 646875 571797 37 571760 divsSeed5 = true := by decide +kernel
private lemma seed6_ok : checkSeed 3234375 2859297 37 2859260 divsSeed6 = true := by decide +kernel
private lemma seed_t23_ok : checkSeed 396675 934 37 897 divsT23 = true := by decide +kernel

private lemma symCov_mul_prime_disjoint {U A : Finset ℕ} {L q : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q)
    (hndvd : ∀ u ∈ U, ¬ q ∣ u)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ U, d) + 1)
    (h2L_A : 2 * L ≤ ∑ d ∈ A, d)
    (hU : ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) - L → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∈ U ∨ ∃ x ∈ A, d = x * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ U, d) + q * (∑ d ∈ A, d) ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) + q * (∑ d ∈ A, d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  set SU := ∑ d ∈ U, d
  set SA := ∑ d ∈ A, d
  let img := A.image (· * q)
  have hdisj : Disjoint U img := by
    rw [Finset.disjoint_left]
    intro d hd himg
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
    exact hndvd (y * q) hd (dvd_mul_left q y)
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SA := by
    rw [Finset.sum_image hinj, ← Finset.sum_mul]; dsimp only [SA]; ring
  refine ⟨U ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdU | hdI
    · exact Or.inl hdU
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
      exact Or.inr ⟨y, hy, rfl⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    by_cases hlow : t ≤ SU - L
    · obtain ⟨T, hT, hs⟩ := hU t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SA - L) + (SU - L)
      · have hqL : q * L + L ≤ t := by omega
        set a := min (SA - L) ((t - L) / q)
        have ha_lo : L ≤ a := by
          apply le_min (by omega)
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          omega
        have ha_hi : a ≤ SA - L := min_le_left _ _
        have hqa_le : q * a ≤ t - L := by
          have hdiv : a ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * a
        have hr_lo : L ≤ r := by omega
        have hr_hi : r ≤ SU - L := by
          by_cases hcmp : (t - L) / q ≤ SA - L
          · have ha_eq : a = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
            omega
          · have ha_eq : a = SA - L := min_eq_left (by omega)
            dsimp only [r]; rw [ha_eq]; omega
        obtain ⟨T1, hT1, hs1⟩ := hU r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hA a ha_lo ha_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hTdisj : Disjoint T1 T2' :=
          Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2'_sub hdisj)
        have hT2'_sum : ∑ d ∈ T2', d = q * a := by
          have hinj2 : ∀ x ∈ T2, ∀ y ∈ T2, x * q = y * q → x = y := fun x hx y hy =>
            hinj x (hT2 hx) y (hT2 hy)
          rw [Finset.sum_image hinj2, ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hTdisj, hs1, hT2'_sum]; omega
      · set s := SU + q * SA - t
        have hs1 : L ≤ s := by omega
        have hqL_le : q * L ≤ SU := by omega
        have hs2 : s ≤ q * (SA - L) + (SU - L) := by
          have hqL2 : q * (SA - L) + q * L = q * SA := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ SA)]
          omega
        by_cases hslow : s ≤ SU - L
        · obtain ⟨T, hT, hs⟩ := hU s hs1 hslow
          have hTsub : T ⊆ U ∪ img := Finset.Subset.trans hT Finset.subset_union_left
          refine ⟨(U ∪ img) \ T, Finset.sdiff_subset, ?_⟩
          have hsd : ∑ d ∈ (U ∪ img) \ T, d + ∑ d ∈ T, d = ∑ d ∈ U ∪ img, d := Finset.sum_sdiff hTsub
          rw [Finset.sum_union hdisj, himg_sum, hs] at hsd
          omega
        · have hqLs : q * L + L ≤ s := by omega
          set a := min (SA - L) ((s - L) / q)
          have ha_lo : L ≤ a := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
            have : L * q = q * L := Nat.mul_comm L q
            omega
          have ha_hi : a ≤ SA - L := min_le_left _ _
          have hqa_le : q * a ≤ s - L := by
            have hdiv : a ≤ (s - L) / q := min_le_right _ _
            exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (s - L) q)
          set r := s - q * a
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ SU - L := by
            by_cases hcmp : (s - L) / q ≤ SA - L
            · have ha_eq : a = (s - L) / q := min_eq_right hcmp
              have hmod : s - L = q * ((s - L) / q) + (s - L) % q := (Nat.div_add_mod (s - L) q).symm
              have hrem : (s - L) % q < q := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
              have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
              omega
            · have ha_eq : a = SA - L := min_eq_left (by omega)
              dsimp only [r]; rw [ha_eq]; omega
          obtain ⟨T1, hT1, hs1'⟩ := hU r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2'⟩ := hA a ha_lo ha_hi
          let T2' := T2.image (· * q)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hTdisj : Disjoint T1 T2' :=
            Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2'_sub hdisj)
          have hT2'_sum : ∑ d ∈ T2', d = q * a := by
            have hinj2 : ∀ x ∈ T2, ∀ y ∈ T2, x * q = y * q → x = y := fun x hx y hy =>
              hinj x (hT2 hx) y (hT2 hy)
            rw [Finset.sum_image hinj2, ← Finset.sum_mul, hs2']; ring
          have hTsub : T1 ∪ T2' ⊆ U ∪ img := Finset.union_subset_union hT1 hT2'_sub
          refine ⟨(U ∪ img) \ (T1 ∪ T2'), Finset.sdiff_subset, ?_⟩
          have hsd : ∑ d ∈ (U ∪ img) \ (T1 ∪ T2'), d + ∑ d ∈ T1 ∪ T2', d = ∑ d ∈ U ∪ img, d :=
            Finset.sum_sdiff hTsub
          rw [Finset.sum_union hdisj, himg_sum, Finset.sum_union hTdisj, hs1', hT2'_sum] at hsd
          omega

private lemma cover_mul_prime_pow_sym {M L q : ℕ} (hL : 0 < L) (hq : q.Prime) (hcop : Nat.Coprime q M)
    {A0 : Finset ℕ} (hA0_dvd : ∀ d ∈ A0, d ∣ M ∧ d < M)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ A0, d) + 1)
    (h2L : 2 * L ≤ ∑ d ∈ A0, d)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A0, d) - L → ∃ T ⊆ A0, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∃ Ak : Finset ℕ,
      (∀ d ∈ Ak, d ∣ M * q ^ k ∧ d < M * q ^ k) ∧
      q ^ k * (∑ d ∈ A0, d) ≤ ∑ d ∈ Ak, d ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ Ak, d) - L → ∃ T ⊆ Ak, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    refine ⟨A0, by simpa using hA0_dvd, by simp, hcov⟩
  | succ j ih =>
    obtain ⟨Aj, hAj_dvd, hAj_sum, hAj_cov⟩ := ih
    have hndvd : ∀ u ∈ A0, ¬ q ∣ u := by
      intro u hu hqu
      have hqM : q ∣ M := dvd_trans hqu (hA0_dvd u hu).1
      have hq1 : q ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl q) hqM
      exact hq.not_dvd_one hq1
    have h2L_Aj : 2 * L ≤ ∑ d ∈ Aj, d := by
      have h1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
      have h2 : ∑ d ∈ A0, d ≤ q ^ j * (∑ d ∈ A0, d) := Nat.le_mul_of_pos_left _ h1
      omega
    obtain ⟨A', hA'_mem, hA'_sum, hA'_cov⟩ :=
      symCov_mul_prime_disjoint hL hq.two_le hndvd hstep h2L_Aj hcov hAj_cov
    refine ⟨A', ?_, ?_, by rwa [hA'_sum]⟩
    · intro d hd
      have hpow : M * q ^ (j + 1) = (M * q ^ j) * q := by rw [pow_succ]; ring
      rw [hpow]
      rcases hA'_mem d hd with hd0 | ⟨x, hx, rfl⟩
      · have h0 := hA0_dvd d hd0
        have hM_le : M ≤ M * q ^ j := Nat.le_mul_of_pos_right M (Nat.one_le_pow j q hq.pos)
        have hlt : M * q ^ j < (M * q ^ j) * q := by
          have hpos : 0 < M * q ^ j := lt_of_le_of_lt (Nat.zero_le d) (lt_of_lt_of_le h0.2 hM_le)
          exact lt_mul_of_one_lt_right hpos hq.one_lt
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0.1 _) q,
          lt_trans (lt_of_lt_of_le h0.2 hM_le) hlt⟩
      · have hx' := hAj_dvd x hx
        exact ⟨mul_dvd_mul_right hx'.1 q, Nat.mul_lt_mul_of_pos_right hx'.2 hq.pos⟩
    · rw [hA'_sum]
      have hmul : q ^ (j + 1) * (∑ d ∈ A0, d) = q * (q ^ j * (∑ d ∈ A0, d)) := by
        rw [pow_succ']; ring
      rw [hmul]
      have := Nat.mul_le_mul_left q hAj_sum
      omega

private lemma cover_mul_fixed_pow_sym {M C L q : ℕ} (hL : 0 < L) (hq : q.Prime) (hC_dvd : C ∣ M)
    (hcop : Nat.Coprime q C)
    {U A0 : Finset ℕ}
    (hU_dvd : ∀ u ∈ U, u ∣ C ∧ u < M)
    (hU_step : 2 * L + q * L ≤ (∑ d ∈ U, d) + 1)
    (hU_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) - L → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA0_dvd : ∀ d ∈ A0, d ∣ M ∧ d < M)
    (h2L : 2 * L ≤ ∑ d ∈ A0, d)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A0, d) - L → ∃ T ⊆ A0, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∃ Ak : Finset ℕ,
      (∀ d ∈ Ak, d ∣ M * q ^ k ∧ d < M * q ^ k) ∧
      q ^ k * (∑ d ∈ A0, d) ≤ ∑ d ∈ Ak, d ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ Ak, d) - L → ∃ T ⊆ Ak, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    refine ⟨A0, by simpa using hA0_dvd, by simp, hcov⟩
  | succ j ih =>
    obtain ⟨Aj, hAj_dvd, hAj_sum, hAj_cov⟩ := ih
    have hndvd : ∀ u ∈ U, ¬ q ∣ u := by
      intro u hu hqu
      have hqC : q ∣ C := dvd_trans hqu (hU_dvd u hu).1
      have hq1 : q ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl q) hqC
      exact hq.not_dvd_one hq1
    have h2L_Aj : 2 * L ≤ ∑ d ∈ Aj, d := by
      have h1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
      have h2 : ∑ d ∈ A0, d ≤ q ^ j * (∑ d ∈ A0, d) := Nat.le_mul_of_pos_left _ h1
      omega
    obtain ⟨A', hA'_mem, hA'_sum, hA'_cov⟩ :=
      symCov_mul_prime_disjoint hL hq.two_le hndvd hU_step h2L_Aj hU_cov hAj_cov
    refine ⟨A', ?_, ?_, by rwa [hA'_sum]⟩
    · intro d hd
      have hpow : M * q ^ (j + 1) = (M * q ^ j) * q := by rw [pow_succ]; ring
      rw [hpow]
      rcases hA'_mem d hd with hdU | ⟨x, hx, rfl⟩
      · have h0 := hU_dvd d hdU
        have hM_le : M ≤ M * q ^ j := Nat.le_mul_of_pos_right M (Nat.one_le_pow j q hq.pos)
        have hlt : M * q ^ j < (M * q ^ j) * q := by
          have hpos : 0 < M * q ^ j := lt_of_le_of_lt (Nat.zero_le d) (lt_of_lt_of_le h0.2 hM_le)
          exact lt_mul_of_one_lt_right hpos hq.one_lt
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h0.1 hC_dvd) (q ^ j)) q,
          lt_trans (lt_of_lt_of_le h0.2 hM_le) hlt⟩
      · have hx' := hAj_dvd x hx
        exact ⟨mul_dvd_mul_right hx'.1 q, Nat.mul_lt_mul_of_pos_right hx'.2 hq.pos⟩
    · rw [hA'_sum]
      have hmul : q ^ (j + 1) * (∑ d ∈ A0, d) = q * (q ^ j * (∑ d ∈ A0, d)) := by
        rw [pow_succ']; ring
      rw [hmul]
      have := Nat.mul_le_mul_left q hAj_sum
      omega


private lemma seed_for_e5 {e5 : ℕ} (he5 : 2 ≤ e5) (he5_le : e5 ≤ 6) :
    ∃ A0 : Finset ℕ,
      (∀ d ∈ A0, d ∣ 9 * 5 ^ e5 * 23 ∧ d < 9 * 5 ^ e5 * 23) ∧
      9 * 5 ^ e5 * 23 ≤ 2 * (∑ d ∈ A0, d) ∧
      4497 ≤ ∑ d ∈ A0, d ∧
      ∀ t, 37 ≤ t → t ≤ (∑ d ∈ A0, d) - 37 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
  have hcas : e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 5 ∨ e5 = 6 := by omega
  rcases hcas with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hd, hs, hc⟩ := seed_sound seed2_ok
    exact ⟨divsSeed2.toFinset, by simpa using hd, by rw [hs]; decide, le_of_eq hs.symm,
      fun t h1 h2 => hc t h1 (by rw [hs] at h2; omega)⟩
  · obtain ⟨hd, hs, hc⟩ := seed_sound seed3_ok
    exact ⟨divsSeed3.toFinset, by simpa using hd, by rw [hs]; decide, by rw [hs]; omega,
      fun t h1 h2 => hc t h1 (by rw [hs] at h2; omega)⟩
  · obtain ⟨hd, hs, hc⟩ := seed_sound seed4_ok
    exact ⟨divsSeed4.toFinset, by simpa using hd, by rw [hs]; decide, by rw [hs]; omega,
      fun t h1 h2 => hc t h1 (by rw [hs] at h2; omega)⟩
  · obtain ⟨hd, hs, hc⟩ := seed_sound seed5_ok
    exact ⟨divsSeed5.toFinset, by simpa using hd, by rw [hs]; decide, by rw [hs]; omega,
      fun t h1 h2 => hc t h1 (by rw [hs] at h2; omega)⟩
  · obtain ⟨hd, hs, hc⟩ := seed_sound seed6_ok
    exact ⟨divsSeed6.toFinset, by simpa using hd, by rw [hs]; decide, by rw [hs]; omega,
      fun t h1 h2 => hc t h1 (by rw [hs] at h2; omega)⟩

private lemma close_ge37 {e5 e23 e41 e43 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he5 : 2 ≤ e5) (he5_le : e5 ≤ 6) (he23 : 1 ≤ e23) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43)
    (hp1_127 : 127 ≤ p1) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_131 : 131 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_137 : 137 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_139 : 139 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_149 : 149 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5)
    (hn_lt : 9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hΔ_ge : 37 ≤ Δ) :
    (9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Pseudoperfect := by
  set B := 9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_pos : 0 < n := by positivity
  -- Step 1: 10 * Δ < n
  have h10Δ : 10 * Δ < n := by
    have h21 := sigma_n_lt_21_10 (e5 := e5) (e23 := e23) (e41 := e41) (e43 := e43)
      (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) hp1_127 hp2_131 hp3_137 hp4_139 hp5_149
    rw [← hsum_eq, hDelta] at h21
    dsimp only [n, B] at h21 ⊢
    omega
  -- Step 2: Pure-size upper bounds on p1..p5 from n < 10^21
  have h5g : 25 ≤ 5 ^ e5 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by omega : 0 < 5) he5)
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 23) he23
  have h41g : 41 ≤ 41 ^ e41 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 41) he41
  have h43g : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 43) he43
  have hB_ge : 9123525 ≤ B :=
    le_trans (by decide : 9123525 ≤ 9 * 25 * 23 * 41 * 43)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5g) h23g) h41g) h43g)
  have hp1g : 127 ≤ p1 ^ a1 := le_trans hp1_127 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 131 ≤ p2 ^ a2 := le_trans hp2_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 137 ≤ p3 ^ a3 := le_trans hp3_137 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 139 ≤ p4 ^ a4 := le_trans hp4_139 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 149 ≤ p5 ^ a5 := le_trans hp5_149 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
  have hp1_le : p1 ≤ 642 := by
    by_contra hgt
    have h1 : 643 ≤ p1 ^ a1 := le_trans (by omega) hp1a
    have h2 : 643 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 643 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 643 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 643 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge h1) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9123525 * 643 * 643 * 643 * 643 * 643) hmul) hn_lt
  have hp2_le : p2 ≤ 963 := by
    by_contra hgt
    have h2 : 964 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 964 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 964 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 964 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9123525 * 127 * 964 * 964 * 964 * 964) hmul) hn_lt
  have hp3_le : p3 ≤ 1874 := by
    by_contra hgt
    have h3 : 1875 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 1875 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 1875 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9123525 * 127 * 131 * 1875 * 1875 * 1875) hmul) hn_lt
  have hp4_le : p4 ≤ 6934 := by
    by_contra hgt
    have h4 : 6935 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 6935 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9123525 * 127 * 131 * 137 * 6935 * 6935) hmul) hn_lt
  have hp5_le : p5 ≤ 345960 := by
    by_contra hgt
    have h5 : 345961 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hp4g) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9123525 * 127 * 131 * 137 * 139 * 345961) hmul) hn_lt
  -- Step 3: Build [37, SA - 37] seed for B = 9 * 5^e5 * 23^e23 * 41^e41 * 43^e43 with B ≤ 2 * SA
  set M0 := 9 * 5 ^ e5 * 23
  obtain ⟨A0, hA0_dvd, hM0_le_2S0, hS0_ge, hA0_cov⟩ := seed_for_e5 he5 he5_le
  -- Lift 41^e41 onto M0
  have hcop41 : Nat.Coprime 41 M0 :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e5 (by decide))) (by decide)
  obtain ⟨A41, hA41_dvd, hA41_sum, hA41_cov⟩ :=
    cover_mul_prime_pow_sym (M := M0) (L := 37) (q := 41) (by omega) (by norm_num) hcop41
      hA0_dvd (by omega) (by omega) hA0_cov e41
  have hM41_le_2SA41 : M0 * 41 ^ e41 ≤ 2 * (∑ d ∈ A41, d) := by
    have h1 := Nat.mul_le_mul_left (41 ^ e41) hM0_le_2S0
    have h2 := Nat.mul_le_mul_left 2 hA41_sum
    calc M0 * 41 ^ e41 = 41 ^ e41 * M0 := by ring
      _ ≤ 41 ^ e41 * (2 * (∑ d ∈ A0, d)) := h1
      _ = 2 * (41 ^ e41 * (∑ d ∈ A0, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A41, d) := h2
  have hSA41_ge : 4497 * 41 ≤ ∑ d ∈ A41, d := by
    calc 4497 * 41 = 41 * 4497 := by ring
      _ ≤ 41 ^ e41 * (∑ d ∈ A0, d) := Nat.mul_le_mul h41g hS0_ge
      _ ≤ ∑ d ∈ A41, d := hA41_sum
  -- Lift 43^e43 onto M0 * 41^e41
  have hcop43 : Nat.Coprime 43 (M0 * 41 ^ e41) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e5 (by decide))) (by decide))
      (Nat.Coprime.pow_right e41 (by decide))
  obtain ⟨A43, hA43_dvd, hA43_sum, hA43_cov⟩ :=
    cover_mul_prime_pow_sym (M := M0 * 41 ^ e41) (L := 37) (q := 43) (by omega) (by norm_num) hcop43
      hA41_dvd (by omega) (by omega) hA41_cov e43
  set M43 := M0 * 41 ^ e41 * 43 ^ e43
  have hM43_le_2SA43 : M43 ≤ 2 * (∑ d ∈ A43, d) := by
    have h1 := Nat.mul_le_mul_left (43 ^ e43) hM41_le_2SA41
    have h2 := Nat.mul_le_mul_left 2 hA43_sum
    calc M43 = 43 ^ e43 * (M0 * 41 ^ e41) := by dsimp only [M43]; ring
      _ ≤ 43 ^ e43 * (2 * (∑ d ∈ A41, d)) := h1
      _ = 2 * (43 ^ e43 * (∑ d ∈ A41, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A43, d) := h2
  have hSA43_lo : 4497 ≤ ∑ d ∈ A43, d := by
    have h1 : 4497 ≤ 43 ^ e43 * (∑ d ∈ A41, d) := by
      have h43pos : 1 ≤ 43 ^ e43 := Nat.one_le_pow _ _ (by omega)
      have := Nat.mul_le_mul h43pos (by omega : 4497 ≤ ∑ d ∈ A41, d)
      simpa using this
    exact le_trans h1 hA43_sum
  -- Lift 23^(e23 - 1) onto M43 using divsT23 ⊆ divisors(396675 = 9 * 25 * 41 * 43)
  have h396675_dvd : 396675 ∣ M43 := by
    have h5s : 5 ^ e5 = 25 * 5 ^ (e5 - 2) := by
      have : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ (2 + (e5 - 2)) := (pow_add 5 2 (e5 - 2)).symm
      rw [show 2 + (e5 - 2) = e5 by omega] at this
      simpa using this.symm
    have h41s : 41 ^ e41 = 41 * 41 ^ (e41 - 1) := by
      rw [← pow_succ', show e41 - 1 + 1 = e41 by omega]
    have h43s : 43 ^ e43 = 43 * 43 ^ (e43 - 1) := by
      rw [← pow_succ', show e43 - 1 + 1 = e43 by omega]
    refine ⟨5 ^ (e5 - 2) * 23 * 41 ^ (e41 - 1) * 43 ^ (e43 - 1), ?_⟩
    dsimp only [M43, M0]; rw [h5s, h41s, h43s]; ring
  obtain ⟨ht23_dvd, ht23_sum, ht23_cov⟩ := seed_sound seed_t23_ok
  have hM43_ge : 396675 ≤ M43 := Nat.le_of_dvd (by positivity) h396675_dvd
  have ht23_dvd' : ∀ u ∈ divsT23.toFinset, u ∣ 396675 ∧ u < M43 := fun u hu =>
    ⟨(ht23_dvd u hu).1, lt_of_lt_of_le (ht23_dvd u hu).2 hM43_ge⟩
  have ht23_cov' : ∀ t, 37 ≤ t → t ≤ (∑ d ∈ divsT23.toFinset, d) - 37 →
      ∃ T ⊆ divsT23.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    ht23_cov t ht1 (by rw [ht23_sum] at ht2; omega)
  obtain ⟨AB, hAB_dvd0, hAB_sum0, hAB_cov⟩ :=
    cover_mul_fixed_pow_sym (M := M43) (C := 396675) (L := 37) (q := 23) (by omega) (by norm_num)
      h396675_dvd (by decide) ht23_dvd' (by rw [ht23_sum]; omega) ht23_cov'
      hA43_dvd (by omega) hA43_cov (e23 - 1)
  have h23_split : 23 * 23 ^ (e23 - 1) = 23 ^ e23 := by
    rw [← pow_succ', show e23 - 1 + 1 = e23 by omega]
  have hB_eq : M43 * 23 ^ (e23 - 1) = B := by
    dsimp only [M43, M0, B]
    calc 9 * 5 ^ e5 * 23 * 41 ^ e41 * 43 ^ e43 * 23 ^ (e23 - 1)
        = 9 * 5 ^ e5 * (23 * 23 ^ (e23 - 1)) * 41 ^ e41 * 43 ^ e43 := by ring
      _ = 9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 := by rw [h23_split]
  rw [hB_eq] at hAB_dvd0
  have hB_le_2SAB : B ≤ 2 * (∑ d ∈ AB, d) := by
    have h1 := Nat.mul_le_mul_left (23 ^ (e23 - 1)) hM43_le_2SA43
    have h2 := Nat.mul_le_mul_left 2 hAB_sum0
    calc B = 23 ^ (e23 - 1) * M43 := by rw [← hB_eq]; ring
      _ ≤ 23 ^ (e23 - 1) * (2 * (∑ d ∈ A43, d)) := h1
      _ = 2 * (23 ^ (e23 - 1) * (∑ d ∈ A43, d)) := by ring
      _ ≤ 2 * (∑ d ∈ AB, d) := h2
  -- Step 4: Lift across p1^a1..p5^a5
  have hcopB : ∀ {p : ℕ}, p.Prime → 127 ≤ p → Nat.Coprime p B := by
    intro p hp h127
    have hne : ∀ q : ℕ, q.Prime → q < 127 → Nat.Coprime p q := fun q hq hq127 =>
      (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)
    dsimp only [B]
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right
            (Nat.Coprime.pow_right 2 (hne 3 (by norm_num) (by omega)))
            (Nat.Coprime.pow_right e5 (hne 5 (by norm_num) (by omega))))
          (Nat.Coprime.pow_right e23 (hne 23 (by norm_num) (by omega))))
        (Nat.Coprime.pow_right e41 (hne 41 (by norm_num) (by omega))))
      (Nat.Coprime.pow_right e43 (hne 43 (by norm_num) (by omega)))
  obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (M := B) (L := 37) (q := p1) (by omega) hp1_p (hcopB hp1_p hp1_127)
      hAB_dvd0 (by omega) (by omega) hAB_cov a1
  have hM1_le_2SA1 : B * p1 ^ a1 ≤ 2 * (∑ d ∈ A1, d) := by
    have h1 := Nat.mul_le_mul_left (p1 ^ a1) hB_le_2SAB
    have h2 := Nat.mul_le_mul_left 2 hA1_sum
    calc B * p1 ^ a1 = p1 ^ a1 * B := by ring
      _ ≤ p1 ^ a1 * (2 * (∑ d ∈ AB, d)) := h1
      _ = 2 * (p1 ^ a1 * (∑ d ∈ AB, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A1, d) := h2
  have hM1_ge : 9123525 * 127 ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1g
  have hcop2 : Nat.Coprime p2 (B * p1 ^ a1) :=
    Nat.Coprime.mul_right (hcopB hp2_p (by omega))
      (Nat.Coprime.pow_right a1 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega)))
  obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1) (L := 37) (q := p2) (by omega) hp2_p hcop2
      hA1_dvd (by omega) (by omega) hA1_cov a2
  have hM2_le_2SA2 : B * p1 ^ a1 * p2 ^ a2 ≤ 2 * (∑ d ∈ A2, d) := by
    have h1 := Nat.mul_le_mul_left (p2 ^ a2) hM1_le_2SA1
    have h2 := Nat.mul_le_mul_left 2 hA2_sum
    calc B * p1 ^ a1 * p2 ^ a2 = p2 ^ a2 * (B * p1 ^ a1) := by ring
      _ ≤ p2 ^ a2 * (2 * (∑ d ∈ A1, d)) := h1
      _ = 2 * (p2 ^ a2 * (∑ d ∈ A1, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A2, d) := h2
  have hM2_ge : 9123525 * 127 * 131 ≤ B * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hM1_ge hp2g
  have hcop3 : Nat.Coprime p3 (B * p1 ^ a1 * p2 ^ a2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (hcopB hp3_p (by omega))
        (Nat.Coprime.pow_right a1 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega))))
      (Nat.Coprime.pow_right a2 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega)))
  obtain ⟨A3, hA3_dvd, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2) (L := 37) (q := p3) (by omega) hp3_p hcop3
      hA2_dvd (by omega) (by omega) hA2_cov a3
  have hM3_le_2SA3 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤ 2 * (∑ d ∈ A3, d) := by
    have h1 := Nat.mul_le_mul_left (p3 ^ a3) hM2_le_2SA2
    have h2 := Nat.mul_le_mul_left 2 hA3_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = p3 ^ a3 * (B * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ p3 ^ a3 * (2 * (∑ d ∈ A2, d)) := h1
      _ = 2 * (p3 ^ a3 * (∑ d ∈ A2, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A3, d) := h2
  have hM3_ge : 9123525 * 127 * 131 * 137 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hM2_ge hp3g
  have hcop4 : Nat.Coprime p4 (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (hcopB hp4_p (by omega))
          (Nat.Coprime.pow_right a1 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp hd; omega))))
        (Nat.Coprime.pow_right a2 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp hd; omega))))
      (Nat.Coprime.pow_right a3 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp hd; omega)))
  obtain ⟨A4, hA4_dvd, hA4_sum, hA4_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (L := 37) (q := p4)
      (by omega) hp4_p hcop4 hA3_dvd (by omega) (by omega) hA3_cov a4
  have hM4_le_2SA4 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤ 2 * (∑ d ∈ A4, d) := by
    have h1 := Nat.mul_le_mul_left (p4 ^ a4) hM3_le_2SA3
    have h2 := Nat.mul_le_mul_left 2 hA4_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = p4 ^ a4 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      _ ≤ p4 ^ a4 * (2 * (∑ d ∈ A3, d)) := h1
      _ = 2 * (p4 ^ a4 * (∑ d ∈ A3, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A4, d) := h2
  have hM4_ge : 9123525 * 127 * 131 * 137 * 139 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul hM3_ge hp4g
  have hcop5 : Nat.Coprime p5 (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (hcopB hp5_p (by omega))
            (Nat.Coprime.pow_right a1 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hp5_p hp1_p).mp hd; omega))))
          (Nat.Coprime.pow_right a2 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp5_p hp2_p).mp hd; omega))))
        (Nat.Coprime.pow_right a3 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp5_p hp3_p).mp hd; omega))))
      (Nat.Coprime.pow_right a4 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp5_p hp4_p).mp hd; omega)))
  obtain ⟨A5, hA5_dvd, hA5_sum, hA5_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (L := 37) (q := p5)
      (by omega) hp5_p hcop5 hA4_dvd (by omega) (by omega) hA4_cov a5
  have hn_le_2SA5 : n ≤ 2 * (∑ d ∈ A5, d) := by
    have h1 := Nat.mul_le_mul_left (p5 ^ a5) hM4_le_2SA4
    have h2 := Nat.mul_le_mul_left 2 hA5_sum
    calc n = p5 ^ a5 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [n]; ring
      _ ≤ p5 ^ a5 * (2 * (∑ d ∈ A4, d)) := h1
      _ = 2 * (p5 ^ a5 * (∑ d ∈ A4, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A5, d) := h2
  have hn_ge : 1000 ≤ n := le_trans (by decide : 1000 ≤ 9123525 * 127 * 131 * 137 * 139 * 149)
    (Nat.mul_le_mul hM4_ge hp5g)
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Δ hΔ_ge (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := hA5_dvd d (hT_sub hd)
    exact Nat.mem_properDivisors.mpr hpair
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

/- ### Part 3: Pure symbolic closure of `Δ < 37` (box lower bound + `6 ∣ Δ` witnesses) -/

private lemma dvd_delta_of_dvd {n s Δ d : ℕ} (hDelta : s = 2 * n + Δ) (hdn : d ∣ n) (hds : d ∣ s) :
    d ∣ Δ := by
  have hd2n : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
  have hsub : s - 2 * n = Δ := by omega
  rw [← hsub]
  exact Nat.dvd_sub hds hd2n

private lemma close_2221_ge37 {p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (hp1_127 : 127 ≤ p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_131 : 131 ≤ p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_137 : 137 ≤ p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_139 : 139 ≤ p4) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_149 : 149 ≤ p5) (ha5 : 1 ≤ a5)
    (hn_lt : 9 * 5 ^ 2 * 23 ^ 2 * 41 ^ 2 * 43 ^ 1 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (9 * 5 ^ 2 * 23 ^ 2 * 41 ^ 2 * 43 ^ 1 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      13 * sigmaPE 5 2 * sigmaPE 23 2 * sigmaPE 41 2 * sigmaPE 43 1 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (9 * 5 ^ 2 * 23 ^ 2 * 41 ^ 2 * 43 ^ 1 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (9 * 5 ^ 2 * 23 ^ 2 * 41 ^ 2 * 43 ^ 1 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ) :
    37 ≤ Δ := by
  set B2 : ℕ := 9 * 5 ^ 2 * 23 ^ 2 * 41 ^ 2 * 43 ^ 1
  set sB2 : ℕ := 13 * sigmaPE 5 2 * sigmaPE 23 2 * sigmaPE 41 2 * sigmaPE 43 1
  set n := B2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hp1g : 127 ≤ p1 ^ a1 := le_trans hp1_127 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 131 ≤ p2 ^ a2 := le_trans hp2_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 137 ≤ p3 ^ a3 := le_trans hp3_137 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 139 ≤ p4 ^ a4 := le_trans hp4_139 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 149 ≤ p5 ^ a5 := le_trans hp5_149 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have hp1a : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
  have hu1 : p1 ≤ 163 := by
    by_contra hgt
    have h1 : 164 ≤ p1 ^ a1 := le_trans (by omega) hp1a
    have h2 : 164 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 164 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 164 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 164 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B2 h1) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B2 * 164 * 164 * 164 * 164 * 164) hmul) hn_lt
  have hu2 : p2 ≤ 173 := by
    by_contra hgt
    have h2 : 174 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 174 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 174 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 174 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B2 hp1g) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B2 * 127 * 174 * 174 * 174 * 174) hmul) hn_lt
  have hu3 : p3 ≤ 191 := by
    by_contra hgt
    have h3 : 192 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 192 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 192 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B2 hp1g) hp2g) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B2 * 127 * 131 * 192 * 192 * 192) hmul) hn_lt
  have hu4 : p4 ≤ 225 := by
    by_contra hgt
    have h4 : 226 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 226 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B2 hp1g) hp2g) hp3g) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B2 * 127 * 131 * 137 * 226 * 226) hmul) hn_lt
  have hu5 : p5 ≤ 366 := by
    by_contra hgt
    have h5 : 367 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B2 hp1g) hp2g) hp3g) hp4g) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ B2 * 127 * 131 * 137 * 139 * 367) hmul) hn_lt
  have hq1 := pow_mul_succ_le_sigmaPE_mul ha1 hu1
  have hq2 := pow_mul_succ_le_sigmaPE_mul ha2 hu2
  have hq3 := pow_mul_succ_le_sigmaPE_mul ha3 hu3
  have hq4 := pow_mul_succ_le_sigmaPE_mul ha4 hu4
  have hq5 := pow_mul_succ_le_sigmaPE_mul ha5 hu5
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1 hq2) hq3) hq4) hq5
  have hconst : 201 * B2 * 163 * 173 * 191 * 225 * 366 ≤
      100 * sB2 * 164 * 174 * 192 * 226 * 367 := by decide
  set P := p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set S := sB2 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have h201 : (163 * 173 * 191 * 225 * 366) * (201 * n) ≤
      (163 * 173 * 191 * 225 * 366) * (100 * S) := by
    have h1 := Nat.mul_le_mul_right P hconst
    have h2 := Nat.mul_le_mul_left (100 * sB2) hprod
    calc (163 * 173 * 191 * 225 * 366) * (201 * n)
        = (201 * B2 * 163 * 173 * 191 * 225 * 366) * P := by dsimp only [n, P]; ring
      _ ≤ (100 * sB2 * 164 * 174 * 192 * 226 * 367) * P := h1
      _ = 100 * sB2 * (p1 ^ a1 * 164 * (p2 ^ a2 * 174) * (p3 ^ a3 * 192) * (p4 ^ a4 * 226) * (p5 ^ a5 * 367)) := by
          dsimp only [P]; ring
      _ ≤ 100 * sB2 * (sigmaPE p1 a1 * 163 * (sigmaPE p2 a2 * 173) * (sigmaPE p3 a3 * 191) *
            (sigmaPE p4 a4 * 225) * (sigmaPE p5 a5 * 366)) := h2
      _ = (163 * 173 * 191 * 225 * 366) * (100 * S) := by dsimp only [S]; ring
  have h201' : 201 * n ≤ 100 * S := Nat.le_of_mul_le_mul_left h201 (by omega)
  have hS_eq : S = 2 * n + Δ := by rw [← hsum_eq, hDelta]
  have hn_ge : 3700 ≤ n :=
    le_trans (by decide : 3700 ≤ B2 * 127 * 131 * 137 * 139 * 149)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B2 hp1g) hp2g) hp3g) hp4g) hp5g)
  omega

private lemma close_mult6 {n Δ : ℕ} (hn_pos : 0 < n) (h5175 : 5175 ∣ n) (h5175_lt : 5175 < n)
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hΔ_in : Δ = 6 ∨ Δ = 12 ∨ Δ = 18 ∨ Δ = 24 ∨ Δ = 30 ∨ Δ = 36) :
    n.Pseudoperfect := by
  have hpd : ∀ d : ℕ, d ∣ 5175 → d < 5175 → d ∈ n.properDivisors := fun d hd1 hd2 =>
    Nat.mem_properDivisors.mpr ⟨dvd_trans hd1 h5175, lt_trans hd2 h5175_lt⟩
  rcases hΔ_in with rfl | rfl | rfl | rfl | rfl | rfl
  · refine pseudoperfect_of_complement hn_pos hDelta {1, 5} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact hpd _ (by decide) (by omega)
  · refine pseudoperfect_of_complement hn_pos hDelta {3, 9} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact hpd _ (by decide) (by omega)
  · refine pseudoperfect_of_complement hn_pos hDelta {3, 15} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact hpd _ (by decide) (by omega)
  · refine pseudoperfect_of_complement hn_pos hDelta {1, 23} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact hpd _ (by decide) (by omega)
  · refine pseudoperfect_of_complement hn_pos hDelta {5, 25} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact hpd _ (by decide) (by omega)
  · refine pseudoperfect_of_complement hn_pos hDelta {1, 3, 9, 23} ?_ (by decide)
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact hpd _ (by decide) (by omega)

private def checkPrefix (e5 e23 e41 e43 : ℕ) : Bool :=
  let B := 9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43
  let sB := 13 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43
  decide (LIMIT ≤ B * 127 * 131 * 137 * 139 * 149) ||
  ((e5 == 2) && (e23 == 2) && (e41 == 2) && (e43 == 1)) ||
  ((sB % 2 == 0) && (sB % 3 == 0))

private lemma all_135_checked :
    ([2, 3, 4, 5, 6].all fun e5 =>
     [1, 2, 3].all fun e23 =>
     [1, 2, 3].all fun e41 =>
     [1, 2, 3].all fun e43 => checkPrefix e5 e23 e41 e43) = true := by decide +kernel

private lemma eq_2_6 {x : ℕ} (h1 : 2 ≤ x) (h2 : x ≤ 6) : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
private lemma eq_1_3 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 3) : x = 1 ∨ x = 2 ∨ x = 3 := by omega

private theorem h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hAllPr, hAllPw⟩
  dsimp only
  intro hn_lt hWeird _hPrim
  -- Unpack xs (5 prefix slots)
  rcases hxs with _ | ⟨hs3, hxs⟩
  rcases hxs with _ | ⟨hs5, hxs⟩
  rcases hxs with _ | ⟨hs23, hxs⟩
  rcases hxs with _ | ⟨hs41, hxs⟩
  rcases hxs with _ | ⟨hs43, hxs⟩
  cases hxs
  rename_i x3 x5 x23 x41 x43
  rcases x3 with ⟨p3_, e3⟩; rcases x5 with ⟨p5_, e5⟩; rcases x23 with ⟨p23_, e23⟩
  rcases x41 with ⟨p41_, e41⟩; rcases x43 with ⟨p43_, e43⟩
  rcases hs3 with ⟨_, rfl, _, he3_eq⟩; have he3 : e3 = 2 := (he3_eq rfl).symm; subst he3
  rcases hs5 with ⟨_, rfl, he5, _⟩
  rcases hs23 with ⟨_, rfl, he23, _⟩
  rcases hs41 with ⟨_, rfl, he41, _⟩
  rcases hs43 with ⟨_, rfl, he43, _⟩
  dsimp only at he5 he23 he41 he43
  -- Unpack ys (5 tail primes)
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩ <;> simp at hys_len
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩
  rcases y4 with ⟨p4, a4⟩; rcases y5 with ⟨p5, a5⟩
  simp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_115, _, hp1_p, hp1_odd, ha1,
    hp12, _, hp2_p, hp2_odd, ha2,
    hp23, _, hp3_p, hp3_odd, ha3,
    hp34, _, hp4_p, hp4_odd, ha4,
    hp45, _, hp5_p, hp5_odd, ha5, _⟩
  have hp1_127 : 127 ≤ p1 := prime_ge_127 hp1_115 hp1_p hp1_odd
  have hp2_131 : 131 ≤ p2 := prime_ge_131 (by omega) hp2_p hp2_odd
  have hp3_137 : 137 ≤ p3 := prime_ge_137 (by omega) hp3_p hp3_odd
  have hp4_139 : 139 ≤ p4 := by omega
  have hp5_149 : 149 ≤ p5 := prime_ge_149 (by omega) hp5_p hp5_odd
  -- Normalize n and ∑ d ∈ n.divisors, d
  set L : List (ℕ × ℕ) := [(3, 2), (5, e5), (23, e23), (41, e41), (43, e43), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]
  have hn_eq : (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod =
      9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [L]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  set n := 9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  change (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod < LIMIT at hn_lt
  change Nat.Weird (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod at hWeird
  rw [hn_eq] at hn_lt hWeird
  have hsum_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    have hs := sum_divisors_eq_prod_sigmaPE L hAllPr hAllPw
    rw [hn_eq] at hs
    have h13 : sigmaPE 3 2 = 13 := by decide
    rw [hs]; dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← h13]; ring
  -- Unpack Weird → Abundant ∧ ¬ Pseudoperfect
  rcases hWeird with ⟨hAbund, hNotPP⟩
  rw [Nat.Abundant] at hAbund
  have hn_pos : 0 < n := by positivity
  have hsum_gt : 2 * n < ∑ d ∈ n.divisors, d := by
    have h2 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  -- Size caps on prefix exponents (used in both branches)
  have h5g : 25 ≤ 5 ^ e5 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by omega : 0 < 5) he5)
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 23) he23
  have h41g : 41 ≤ 41 ^ e41 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 41) he41
  have h43g : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 43) he43
  have hp1g : 127 ≤ p1 ^ a1 := le_trans hp1_127 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 131 ≤ p2 ^ a2 := le_trans hp2_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 137 ≤ p3 ^ a3 := le_trans hp3_137 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 139 ≤ p4 ^ a4 := le_trans hp4_139 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 149 ≤ p5 ^ a5 := le_trans hp5_149 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have he5_le : e5 ≤ 6 := by
    by_contra hgt
    have hpow : 5 ^ 7 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h9 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hpow) h23g) h41g) h43g) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9 * 5 ^ 7 * 23 * 41 * 43 * 127 * 131 * 137 * 139 * 149) h9) hn_lt
  have he23_le : e23 ≤ 3 := by
    by_contra hgt
    have hpow : 23 ^ 4 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) (by omega)
    have h9 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5g) hpow) h41g) h43g) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9 * 25 * 23 ^ 4 * 41 * 43 * 127 * 131 * 137 * 139 * 149) h9) hn_lt
  have he41_le : e41 ≤ 3 := by
    by_contra hgt
    have hpow : 41 ^ 4 ≤ 41 ^ e41 := Nat.pow_le_pow_right (by omega) (by omega)
    have h9 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5g) h23g) hpow) h43g) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9 * 25 * 23 * 41 ^ 4 * 43 * 127 * 131 * 137 * 139 * 149) h9) hn_lt
  have he43_le : e43 ≤ 3 := by
    by_contra hgt
    have hpow : 43 ^ 4 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by omega) (by omega)
    have h9 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5g) h23g) h41g) hpow) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 9 * 25 * 23 * 41 * 43 ^ 4 * 127 * 131 * 137 * 139 * 149) h9) hn_lt
  -- Case 1: Δ ≥ 37 → Pseudoperfect via certified [37, S - 37] lifting
  by_cases h37 : 37 ≤ Δ
  · exact hNotPP (close_ge37 he5 he5_le he23 he41 he43 hp1_127 hp1_p ha1 hp12 hp2_131 hp2_p ha2
      hp23 hp3_137 hp3_p ha3 hp34 hp4_139 hp4_p ha4 hp45 hp5_149 hp5_p ha5 hn_lt hsum_eq hDelta h37)
  -- Case 2: Δ < 37 → all 135 prefix tuples are either ≥ LIMIT, (2,2,2,1), or 6 ∣ sB
  have hckP : checkPrefix e5 e23 e41 e43 = true := by
    have hall := all_135_checked
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hall
    exact hall e5 (eq_2_6 he5 he5_le) e23 (eq_1_3 he23 he23_le) e41 (eq_1_3 he41 he41_le) e43 (eq_1_3 he43 he43_le)
  unfold checkPrefix at hckP
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hckP
  set B := 9 * 5 ^ e5 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43
  set sB := 13 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43
  rcases hckP with (hlim | ⟨⟨⟨he5_2, he23_2⟩, he41_2⟩, he43_1⟩) | ⟨hmod2, hmod3⟩
  · have hle : B * 127 * 131 * 137 * 139 * 149 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans hlim hle) hn_lt
  · subst he5_2 he23_2 he41_2 he43_1
    exact h37 (close_2221_ge37 hp1_127 ha1 hp12 hp2_131 ha2 hp23 hp3_137 ha3 hp34 hp4_139 ha4 hp45 hp5_149 ha5 hn_lt hsum_eq hDelta)
  · have hsB_dvd : sB ∣ ∑ d ∈ n.divisors, d := by
      rw [hsum_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl sB) _) _) _) _) _
    have h2_sig : 2 ∣ ∑ d ∈ n.divisors, d := dvd_trans (Nat.dvd_of_mod_eq_zero hmod2) hsB_dvd
    have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := dvd_trans (Nat.dvd_of_mod_eq_zero hmod3) hsB_dvd
    have h3_n : 3 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _) _) _) _) _) _
    have h2_Δ : 2 ∣ Δ := by
      rcases h2_sig with ⟨q, hq⟩
      exact ⟨q - n, by omega⟩
    have h3_Δ : 3 ∣ Δ := dvd_delta_of_dvd hDelta h3_n h3_sig
    have hΔ_in : Δ = 6 ∨ Δ = 12 ∨ Δ = 18 ∨ Δ = 24 ∨ Δ = 30 ∨ Δ = 36 := by
      rcases h2_Δ with ⟨a, ha⟩
      rcases h3_Δ with ⟨b, hb⟩
      omega
    have h5175_dvd : 5175 ∣ n := by
      have h5s : 5 ^ e5 = 25 * 5 ^ (e5 - 2) := by
        have : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ (2 + (e5 - 2)) := (pow_add 5 2 (e5 - 2)).symm
        rw [show 2 + (e5 - 2) = e5 by omega] at this
        simpa using this.symm
      have h23s : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
        rw [← pow_succ', show e23 - 1 + 1 = e23 by omega]
      refine ⟨5 ^ (e5 - 2) * 23 ^ (e23 - 1) * 41 ^ e41 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
      dsimp only [n]; rw [h5s, h23s]; ring
    have h5175_lt : 5175 < n := by
      have hB_ge : 9123525 ≤ B :=
        le_trans (by decide : 9123525 ≤ 9 * 25 * 23 * 41 * 43)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5g) h23g) h41g) h43g)
      have hn_ge : 9123525 * 127 * 131 * 137 * 139 * 149 ≤ n :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hp4g) hp5g
      exact lt_of_lt_of_le (by decide : 5175 < 9123525 * 127 * 131 * 137 * 139 * 149) hn_ge
    exact hNotPP (close_mult6 hn_pos h5175_dvd h5175_lt hDelta hΔ_in)

end Erdos470Cutoff115H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := Erdos470Cutoff115H2.h2_proof
