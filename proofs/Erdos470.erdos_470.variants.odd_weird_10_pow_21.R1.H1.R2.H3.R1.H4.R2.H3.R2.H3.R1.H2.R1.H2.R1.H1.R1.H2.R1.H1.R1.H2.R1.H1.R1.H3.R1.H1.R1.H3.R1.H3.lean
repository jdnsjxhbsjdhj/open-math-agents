import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1

/-!
# Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3`

Direct four-tail box closure for Erdős Problem #470 (`odd_weird_10_pow_21`): closes
`[(3, 1, true), (5, 2, false), (13, 1, false), (17, 1, false), (43, 1, false)]`
with cutoff `75`, `4` tails, and bound `10 ^ 21`.

## Attribution
- P. Erdős Problem #470 (`odd_weird_10_pow_21`) and Wenjie Fang (2022), arXiv:2207.12906.
- Defining reduction on canonical `main` `82be869213efd21622247284d2b095bfd27eec1b`
  (blob `215758e85e326b7bef547283be517496f160fb67`).
- Adapts Math Neon 3's accepted interval-lifting, symbolic final-prime closure, and sharded
  `walkPow`/`checkLeaf` frameworks (and related four-tail sieve methods by Math Neon 1) for `@bdolan02`.

## Proof Outline
1. **Purely symbolic `Δ ≥ 28` closure (zero leaf search):** Excludes composite `75` and `77`, so
   `79 ≤ p₁`. The prefix ratio `24192 * σ(M₄₃) < 47515 * M₄₃` gives `p₁ ≤ 218` and `2 * σ(n) < 5 * n`.
   Seed `16,575 = 3·5²·13·17` (`[28, 14,645]`) + residue lifts `R5`, `R13`, `R17` + `43^{e₄₃}`
   (`142545 * U₄₃ = 128876 * M₄₃`) + `p₁^{a₁}` + size-bounded `p₂^{a₂}` (`p₂ < 26,100`) +
   size-bounded `p₃^{a₃}` (`p₃ < 469,000`) lift to `Covers M₃ 28 U₃` with `128876 * M₃ ≤ 142545 * U₃`,
   `M₃ ≥ 378,540,363,825`, and `U₃ ≥ 355,079,155,200`. Deficiency `D₃ ≥ 2` (`4 ∣ σ(M₃)`, odd `M₃`)
   and five-way `close_ge28_from_M3` (`T`, `M₃+T`, `M₃+5p₄+T`, `p₄+T`, `5p₄+T`) close all `Δ ≥ 28`.
2. **Low-excess closure:** `4 ∣ σ(n)` and odd `n` give `Δ ≡ 2 (mod 4)`. Explicit subsets `{1,5}`,
   `{1,13}`, `{5,13}`, `{1,3,5,13}`, `{1,25}` close `Δ ∈ {6, 14, 18, 22, 26}`, leaving only
   `Δ ∈ {2, 10}`. Both force `3, 25, 13, 17, 43 ∤ σ(n)`. Size forces `e₅ ≤ 12`, and four tiny
   `decide +kernel` shards (`1,936` active leaves total, zero `p₂`/`p₃`/`p₄` prime tables) verify
   `Δ ∉ {2, 10}`.
-/

namespace Erdos470Cutoff75H3Proof


private def BOUND : ℕ := 1000000000000000000000

/- ### Part 1: Basic `sigmaPE` and divisor-sum utilities -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    dsimp only [sigmaPE]
    rw [add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
    have h1 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h1, show 1 + (p - 1) = p by omega]; ring

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have hcomm : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma pred_mul_le {p q : ℕ} (hp : 1 ≤ p) (h : p ≤ q) :
    (p - 1) * q ≤ p * (q - 1) := by
  have h1 : (p - 1) * q + q = p * q := by
    calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
      _ = p * q := by rw [Nat.sub_add_cancel hp]
  have h2 : p * (q - 1) + p = p * q := by
    calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
      _ = p * q := by rw [Nat.sub_add_cancel (by omega)]
  omega

private lemma sigmaPE_le_ratio {p a q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigmaPE p a < q * p ^ a := by
  have h1 : (p - 1) * sigmaPE p a < p * p ^ a := sigmaPE_lt_mul p a (by omega)
  have h2 : (q - 1) * p ≤ q * (p - 1) := pred_mul_le (by omega) hqp
  have h3 : (q - 1) * p * sigmaPE p a ≤ q * (p - 1) * sigmaPE p a := Nat.mul_le_mul_right _ h2
  have h4 : q * ((p - 1) * sigmaPE p a) < q * (p * p ^ a) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h5 : p * ((q - 1) * sigmaPE p a) < p * (q * p ^ a) := by
    calc p * ((q - 1) * sigmaPE p a) = (q - 1) * p * sigmaPE p a := by ring
      _ ≤ q * (p - 1) * sigmaPE p a := h3
      _ = q * ((p - 1) * sigmaPE p a) := by ring
      _ < q * (p * p ^ a) := h4
      _ = p * (q * p ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range (e + 1), p ^ x = ∑ d ∈ (p ^ e).divisors, d := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [hprev, ih]; rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hm := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)

private lemma prime_mod_ne_zero {p q : ℕ} (hp : p.Prime) (hq_ge : 2 ≤ q) (hlt : q < p) :
    p % q ≠ 0 := by
  intro h0
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private lemma le_pow_of_pos {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma pseudoperfect_of_excess_sum {n : ℕ} (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hdiv_eq : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
    rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
  have hprop_gt : n < ∑ d ∈ n.properDivisors, d := by omega
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff hT_sub (f := id)
  simp only [id_eq] at hs
  omega

private lemma deficient_mul_lt {d n : ℕ} (hd_dvd : d ∣ n) (hd_lt : d < n)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  have h1 := hdef d hmem
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this; rw [zero_dvd_iff] at hd_dvd; omega
  have hdiv : ∑ x ∈ d.divisors, x = d + ∑ x ∈ d.properDivisors, x := by
    rw [← Nat.cons_self_properDivisors hd_pos.ne', Finset.sum_cons]
  have hprop : ∑ x ∈ d.properDivisors, x < d := h1
  omega

/- ### Part 2: Certified interval-union seed (`subsetSumIvs`) and fixed-endpoint lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: xs =>
    if iv.2 + 1 < x.1 then iv :: x :: xs
    else if x.2 + 1 < iv.1 then x :: insertIv iv xs
    else insertIv (min iv.1 x.1, max iv.2 x.2) xs

private def unionIvs (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => acc
  | iv :: rest => unionIvs (insertIv iv acc) rest

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | d :: ds =>
    let ivs := subsetSumIvs ds
    unionIvs ivs (ivs.map fun (a, b) => (a + d, b + d))

private def inIvs (ivs : List (ℕ × ℕ)) (t : ℕ) : Prop :=
  ∃ iv ∈ ivs, iv.1 ≤ t ∧ t ≤ iv.2

private lemma inIvs_insertIv {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)} {t : ℕ}
    (h : inIvs (insertIv iv ivs) t) :
    (iv.1 ≤ t ∧ t ≤ iv.2) ∨ inIvs ivs t := by
  induction ivs generalizing iv with
  | nil =>
    rcases h with ⟨x, hx, h1, h2⟩
    simp only [insertIv, List.mem_singleton] at hx
    subst hx; exact Or.inl ⟨h1, h2⟩
  | cons x xs ih =>
    unfold insertIv at h
    split_ifs at h with h1 h2
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl ⟨hy1, hy2⟩
      · exact Or.inr ⟨y, hy', hy1, hy2⟩
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr ⟨y, List.mem_cons_self, hy1, hy2⟩
      · rcases ih ⟨y, hy', hy1, hy2⟩ with hL | ⟨z, hz, hz1, hz2⟩
        · exact Or.inl hL
        · exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩
    · rcases ih h with ⟨hm1, hm2⟩ | ⟨z, hz, hz1, hz2⟩
      · by_cases ht : t ≤ iv.2
        · by_cases ht2 : iv.1 ≤ t
          · exact Or.inl ⟨ht2, ht⟩
          · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
        · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
      · exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩

private lemma inIvs_unionIvs {acc src : List (ℕ × ℕ)} {t : ℕ}
    (h : inIvs (unionIvs acc src) t) :
    inIvs src t ∨ inIvs acc t := by
  induction src generalizing acc with
  | nil => exact Or.inr h
  | cons iv rest ih =>
    rcases ih h with hR | hA
    · rcases hR with ⟨x, hx, h1, h2⟩
      exact Or.inl ⟨x, List.mem_cons_of_mem iv hx, h1, h2⟩
    · rcases inIvs_insertIv hA with ⟨h1, h2⟩ | hAcc
      · exact Or.inl ⟨iv, List.mem_cons_self, h1, h2⟩
      · exact Or.inr hAcc

private lemma subsetSumIvs_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ t, inIvs (subsetSumIvs l) t →
      ∃ T ⊆ l.toFinset, ∑ x ∈ T, x = t
  | [], _, t, h => by
    rcases h with ⟨iv, hiv, hlo, hhi⟩
    simp only [subsetSumIvs, List.mem_singleton] at hiv
    subst hiv
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp only [Finset.sum_empty]; omega
  | d :: ds, hnd, t, h => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_nmem, hds_nd⟩
    unfold subsetSumIvs at h
    rcases inIvs_unionIvs h with hshift | hkeep
    · rcases hshift with ⟨iv, hiv, hlo, hhi⟩
      rcases List.mem_map.mp hiv with ⟨⟨a, b⟩, hab, rfl⟩
      dsimp only at hlo hhi
      have hge : d ≤ t := by omega
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        subsetSumIvs_sound ds hds_nd (t - d) ⟨(a, b), hab, by omega, by omega⟩
      have hd_nmemT : d ∉ T := fun hdT =>
        hd_nmem (List.mem_toFinset.mp (hT_sub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hxT)))
      · rw [Finset.sum_insert hd_nmemT, hT_sum]; omega
    · obtain ⟨T, hT_sub, hT_sum⟩ := subsetSumIvs_sound ds hds_nd t hkeep
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hx)))

private def Covers (m L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t

private def CoversFinset (S : Finset ℕ) (L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ S, ∑ d ∈ T, d = t

private lemma coversFinset_insert {S : Finset ℕ} {x L U : ℕ}
    (hcov : CoversFinset S L U) (hx_nmem : x ∉ S) (hx_le : x + L ≤ U + 1) :
    CoversFinset (insert x S) L (U + x) := by
  intro t hlo hhi
  by_cases hle : t ≤ U
  · obtain ⟨T, hT_sub, hT_sum⟩ := hcov t hlo hle
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.subset_insert x S), hT_sum⟩
  · have hlo' : L ≤ t - x := by omega
    have hhi' : t - x ≤ U := by omega
    obtain ⟨T, hT_sub, hT_sum⟩ := hcov (t - x) hlo' hhi'
    have hx_nmemT : x ∉ T := fun hxT => hx_nmem (hT_sub hxT)
    refine ⟨insert x T, Finset.insert_subset_insert x hT_sub, ?_⟩
    rw [Finset.sum_insert hx_nmemT, hT_sum]; omega


private def seed8 : List ℕ := [1, 3, 5, 13, 15, 17, 25, 39]

private lemma seed8_nodup : seed8.Nodup := by decide +kernel

private lemma seed8_mem_ivs : (28, 90) ∈ subsetSumIvs seed8 := by decide +kernel

private lemma coversFinset_seed8 : CoversFinset seed8.toFinset 28 90 := by
  intro t hlo hhi
  exact subsetSumIvs_sound seed8 seed8_nodup t ⟨(28, 90), seed8_mem_ivs, hlo, hhi⟩

private lemma covers_16575 : Covers 16575 28 14645 := by
  have h1 := coversFinset_insert coversFinset_seed8 (x := 51) (by decide) (by omega)
  have h2 := coversFinset_insert h1 (x := 65) (by decide) (by omega)
  have h3 := coversFinset_insert h2 (x := 75) (by decide) (by omega)
  have h4 := coversFinset_insert h3 (x := 85) (by decide) (by omega)
  have h5 := coversFinset_insert h4 (x := 195) (by decide) (by omega)
  have h6 := coversFinset_insert h5 (x := 221) (by decide) (by omega)
  have h7 := coversFinset_insert h6 (x := 255) (by decide) (by omega)
  have h8 := coversFinset_insert h7 (x := 325) (by decide) (by omega)
  have h9 := coversFinset_insert h8 (x := 425) (by decide) (by omega)
  have h10 := coversFinset_insert h9 (x := 663) (by decide) (by omega)
  have h11 := coversFinset_insert h10 (x := 975) (by decide) (by omega)
  have h12 := coversFinset_insert h11 (x := 1105) (by decide) (by omega)
  have h13 := coversFinset_insert h12 (x := 1275) (by decide) (by omega)
  have h14 := coversFinset_insert h13 (x := 3315) (by decide) (by omega)
  have h15 := coversFinset_insert h14 (x := 5525) (by decide) (by omega)
  have hsub : insert 5525 (insert 3315 (insert 1275 (insert 1105 (insert 975 (insert 663 (insert 425 (insert 325 (insert 255 (insert 221 (insert 195 (insert 85 (insert 75 (insert 65 (insert 51 (seed8.toFinset))))))))))))))) ⊆ (16575 : ℕ).properDivisors := by
    intro d hd
    rw [Nat.mem_properDivisors]
    revert d hd
    decide
  intro t hlo hhi
  obtain ⟨T, hT_sub, hT_sum⟩ := h15 t hlo (by omega)
  exact ⟨T, Finset.Subset.trans hT_sub hsub, hT_sum⟩

private lemma properDivisors_subset_mul {m q : ℕ} (hq : 2 ≤ q) :
    m.properDivisors ⊆ (m * q).properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  refine ⟨dvd_mul_of_dvd_left hd.1 q, lt_of_lt_of_le hd.2 (Nat.le_mul_of_pos_right m (by omega))⟩

private lemma combine_mul_disjoint {m q : ℕ} {T S : Finset ℕ}
    (hq : 2 ≤ q)
    (hT : T ⊆ m.properDivisors)
    (hS : ∀ s ∈ S, s ∣ m ∧ s < m ∧ ¬ q ∣ s) :
    T.image (q * ·) ∪ S ⊆ (m * q).properDivisors ∧
    ∑ x ∈ T.image (q * ·) ∪ S, x = q * (∑ d ∈ T, d) + ∑ s ∈ S, s := by
  have hdisj : Disjoint (T.image (q * ·)) S := by
    rw [Finset.disjoint_left]
    intro x hxT hxS
    rcases Finset.mem_image.mp hxT with ⟨d, _, rfl⟩
    exact (hS (q * d) hxS).2.2 (dvd_mul_right q d)
  have hsub : T.image (q * ·) ∪ S ⊆ (m * q).properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors]
    rcases Finset.mem_union.mp hx with hxT | hxS
    · rcases Finset.mem_image.mp hxT with ⟨d, hdT, rfl⟩
      have hd := Nat.mem_properDivisors.mp (hT hdT)
      refine ⟨?_, ?_⟩
      · rw [mul_comm m q]; exact Nat.mul_dvd_mul_left q hd.1
      · rw [mul_comm m q]; exact Nat.mul_lt_mul_of_pos_left hd.2 (by omega)
    · have hs := hS x hxS
      have hpos : 0 < q := by omega
      exact ⟨dvd_mul_of_dvd_left hs.1 q, lt_of_lt_of_le hs.2.1 (Nat.le_mul_of_pos_right m hpos)⟩
  have hsum : ∑ x ∈ T.image (q * ·) ∪ S, x = q * (∑ d ∈ T, d) + ∑ s ∈ S, s := by
    rw [Finset.sum_union hdisj]
    have hinj : Function.Injective (fun d : ℕ => q * d) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum]
  exact ⟨hsub, hsum⟩

private lemma covers_mul_res {m q L U : ℕ} {R : Finset ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hcov : Covers m L U)
    (hR_sub : ∀ d ∈ R, d ∣ m ∧ d < m ∧ ¬ q ∣ d)
    (hR_res : ∀ rem < q, ∃ S ⊆ R, (∑ d ∈ S, d) % q = rem)
    (hstep : q * L + ∑ d ∈ R, d ≤ U + 1) :
    Covers (m * q ^ r) L (q ^ r * U) := by
  induction r with
  | zero => simpa using hcov
  | succ r ih =>
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by omega))
    have hU_le : U ≤ q ^ r * U := Nat.le_mul_of_pos_left U hqpow_pos
    have hmul_eq : m * q ^ (r + 1) = m * q ^ r * q := by ring
    have hU_eq : q ^ (r + 1) * U = q * (q ^ r * U) := by ring
    rw [hmul_eq, hU_eq]
    intro t hlo hhi
    by_cases hle : t ≤ q ^ r * U
    · obtain ⟨T, hT_sub, hT_sum⟩ := ih t hlo hle
      exact ⟨T, Finset.Subset.trans hT_sub (properDivisors_subset_mul hq), hT_sum⟩
    · obtain ⟨S, hS_sub, hS_mod⟩ := hR_res (t % q) (Nat.mod_lt t (by omega))
      have hS_le : ∑ d ∈ S, d ≤ ∑ d ∈ R, d :=
        Finset.sum_le_sum_of_subset hS_sub
      have hdiff_ge : q * L ≤ t - ∑ d ∈ S, d := by omega
      have hdiff_le : t - ∑ d ∈ S, d ≤ q * (q ^ r * U) := by omega
      have hS_le_t : ∑ d ∈ S, d ≤ t := by omega
      have hdvd : q ∣ t - ∑ d ∈ S, d := by
        have ht_dm : q * (t / q) + t % q = t := Nat.div_add_mod t q
        have hS_dm : q * ((∑ d ∈ S, d) / q) + (∑ d ∈ S, d) % q = ∑ d ∈ S, d :=
          Nat.div_add_mod (∑ d ∈ S, d) q
        refine ⟨t / q - (∑ d ∈ S, d) / q, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      set k := (t - ∑ d ∈ S, d) / q
      have hqk : q * k = t - ∑ d ∈ S, d := Nat.mul_div_cancel' hdvd
      have hk_lo : L ≤ k := by
        have : q * L ≤ q * k := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hk_hi : k ≤ q ^ r * U := by
        have : q * k ≤ q * (q ^ r * U) := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      obtain ⟨T, hT_sub, hT_sum⟩ := ih k hk_lo hk_hi
      have hS_ok : ∀ s ∈ S, s ∣ m * q ^ r ∧ s < m * q ^ r ∧ ¬ q ∣ s := fun s hs => by
        have h := hR_sub s (hS_sub hs)
        exact ⟨dvd_mul_of_dvd_left h.1 (q ^ r),
          lt_of_lt_of_le h.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), h.2.2⟩
      obtain ⟨hsub', hsum'⟩ := combine_mul_disjoint hq hT_sub hS_ok
      refine ⟨T.image (q * ·) ∪ S, hsub', ?_⟩
      rw [hsum', hT_sum, hqk]; omega

private lemma coprime_not_dvd_of_dvd {m q s : ℕ} (hq : 2 ≤ q) (hcop : m.Coprime q) (hs : s ∣ m) :
    ¬ q ∣ s := by
  intro hqs
  have hqm : q ∣ m := dvd_trans hqs hs
  have h1 : q ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (by rw [mul_one]; exact hqm)
  have := Nat.le_of_dvd (by decide) h1
  omega

private lemma covers_mul_coprime_one {m q L U : ℕ}
    (hq : 2 ≤ q) (hL : 1 ≤ L) (hcop : m.Coprime q)
    (hcov : Covers m L U) (hstep : (q + 1) * L + q ≤ U + 2) :
    Covers (m * q) L ((q + 1) * U) := by
  have hqL : q * L + L + q ≤ U + 2 := by
    have : (q + 1) * L = q * L + L := by ring
    omega
  have hLqU : L + q - 1 ≤ U := by
    have : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hLU : L ≤ U := by omega
  intro t hlo hhi
  by_cases h1 : t ≤ U
  · obtain ⟨T, hT_sub, hT_sum⟩ := hcov t hlo h1
    exact ⟨T, Finset.Subset.trans hT_sub (properDivisors_subset_mul hq), hT_sum⟩
  · by_cases h2 : t ≤ q * U + L
    · set rem := (t - L) % q
      set r := L + rem
      set k := (t - L) / q
      have hrem_lt : rem < q := Nat.mod_lt (t - L) (by omega)
      have hr_lo : L ≤ r := by omega
      have hr_hi : r ≤ U := by omega
      have hdiv_mod : q * k + rem = t - L := Nat.div_add_mod (t - L) q
      have hk_lo : L ≤ k := by
        have : q * L ≤ t - L := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this)
      have hk_hi : k ≤ U := by
        have : t - L ≤ q * U := by omega
        exact Nat.div_le_of_le_mul this
      obtain ⟨S, hS_sub, hS_sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T, hT_sub, hT_sum⟩ := hcov k hk_lo hk_hi
      have hS_ok : ∀ s ∈ S, s ∣ m ∧ s < m ∧ ¬ q ∣ s := fun s hs => by
        have hd := Nat.mem_properDivisors.mp (hS_sub hs)
        exact ⟨hd.1, hd.2, coprime_not_dvd_of_dvd hq hcop hd.1⟩
      obtain ⟨hsub', hsum'⟩ := combine_mul_disjoint hq hT_sub hS_ok
      refine ⟨T.image (q * ·) ∪ S, hsub', ?_⟩
      rw [hsum', hT_sum, hS_sum]; omega
    · set r := t - q * U
      have hq1U : (q + 1) * U = q * U + U := by ring
      have hr_lo : L ≤ r := by omega
      have hr_hi : r ≤ U := by omega
      obtain ⟨S, hS_sub, hS_sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T, hT_sub, hT_sum⟩ := hcov U hLU le_rfl
      have hS_ok : ∀ s ∈ S, s ∣ m ∧ s < m ∧ ¬ q ∣ s := fun s hs => by
        have hd := Nat.mem_properDivisors.mp (hS_sub hs)
        exact ⟨hd.1, hd.2, coprime_not_dvd_of_dvd hq hcop hd.1⟩
      obtain ⟨hsub', hsum'⟩ := combine_mul_disjoint hq hT_sub hS_ok
      refine ⟨T.image (q * ·) ∪ S, hsub', ?_⟩
      rw [hsum', hT_sum, hS_sum]; omega

private lemma covers_mul_pow {m q L U : ℕ} (e : ℕ)
    (hq : 2 ≤ q) (hL : 1 ≤ L) (he : 1 ≤ e) (hcop : m.Coprime q)
    (hcov : Covers m L U) (hstep : (q + 1) * L + q ≤ U + 2) :
    Covers (m * q ^ e) L ((q + 1) * q ^ (e - 1) * U) := by
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  clear he
  simp only [Nat.add_sub_cancel]
  have hqL : q * L + L + q ≤ U + 2 := by
    have : (q + 1) * L = q * L + L := by ring
    omega
  have hLqU : L + q - 1 ≤ U := by
    have : L ≤ q * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  induction j with
  | zero =>
    simpa using covers_mul_coprime_one hq hL hcop hcov hstep
  | succ j ih =>
    have hqpow_pos : 0 < q ^ (j + 1) := Nat.pos_of_ne_zero (pow_ne_zero (j + 1) (by omega))
    have hUj_ge : U ≤ (q + 1) * q ^ j * U :=
      Nat.le_mul_of_pos_left U (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (pow_ne_zero j (by omega))))
    have hmul_eq : m * q ^ (j + 1 + 1) = m * q ^ (j + 1) * q := by ring
    have hU_eq : (q + 1) * q ^ (j + 1) * U = q * ((q + 1) * q ^ j * U) := by ring
    rw [hmul_eq, hU_eq]
    intro t hlo hhi
    by_cases h1 : t ≤ (q + 1) * q ^ j * U
    · obtain ⟨T, hT_sub, hT_sum⟩ := ih t hlo h1
      exact ⟨T, Finset.Subset.trans hT_sub (properDivisors_subset_mul hq), hT_sum⟩
    · set rem := (t - L) % q
      set r := L + rem
      set k := (t - L) / q
      have hrem_lt : rem < q := Nat.mod_lt (t - L) (by omega)
      have hr_lo : L ≤ r := by omega
      have hr_hi : r ≤ U := by omega
      have hdiv_mod : q * k + rem = t - L := Nat.div_add_mod (t - L) q
      have hk_lo : L ≤ k := by
        have : q * L ≤ t - L := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this)
      have hk_hi : k ≤ (q + 1) * q ^ j * U := by
        have : t - L ≤ q * ((q + 1) * q ^ j * U) := by omega
        exact Nat.div_le_of_le_mul this
      obtain ⟨S, hS_sub, hS_sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T, hT_sub, hT_sum⟩ := ih k hk_lo hk_hi
      have hS_ok : ∀ s ∈ S, s ∣ m * q ^ (j + 1) ∧ s < m * q ^ (j + 1) ∧ ¬ q ∣ s := fun s hs => by
        have hd := Nat.mem_properDivisors.mp (hS_sub hs)
        exact ⟨dvd_mul_of_dvd_left hd.1 (q ^ (j + 1)),
          lt_of_lt_of_le hd.2 (Nat.le_mul_of_pos_right m hqpow_pos),
          coprime_not_dvd_of_dvd hq hcop hd.1⟩
      obtain ⟨hsub', hsum'⟩ := combine_mul_disjoint hq hT_sub hS_ok
      refine ⟨T.image (q * ·) ∪ S, hsub', ?_⟩
      rw [hsum', hT_sum, hS_sum]; omega


private def R5 : Finset ℕ := {1, 3, 13}
private lemma R5_res : ∀ rem < 5, ∃ S ⊆ R5, (∑ d ∈ S, d) % 5 = rem := by
  intro rem hrem
  interval_cases rem
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{1, 3, 13}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
private lemma R5_ok : ∀ d ∈ R5, d ∣ 16575 ∧ d < 16575 ∧ ¬ 5 ∣ d := by decide

private def R13 : Finset ℕ := {1, 3, 5, 85}
private lemma R13_res : ∀ rem < 13, ∃ S ⊆ R13, (∑ d ∈ S, d) % 13 = rem := by
  intro rem hrem
  interval_cases rem
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{3, 5, 85}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide⟩
  · exact ⟨{85}, by decide, by decide⟩
  · exact ⟨{1, 85}, by decide, by decide⟩
  · exact ⟨{1, 3, 5}, by decide, by decide⟩
  · exact ⟨{3, 85}, by decide, by decide⟩
  · exact ⟨{1, 3, 85}, by decide, by decide⟩
  · exact ⟨{5, 85}, by decide, by decide⟩
private lemma R13_ok : ∀ d ∈ R13, d ∣ 16575 ∧ d < 16575 ∧ ¬ 13 ∣ d := by decide

private def R17 : Finset ℕ := {1, 3, 5, 13, 75}
private lemma R17_res : ∀ rem < 17, ∃ S ⊆ R17, (∑ d ∈ S, d) % 17 = rem := by
  intro rem hrem
  interval_cases rem
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{1, 5, 13}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide⟩
  · exact ⟨{75}, by decide, by decide⟩
  · exact ⟨{1, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5}, by decide, by decide⟩
  · exact ⟨{3, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 75}, by decide, by decide⟩
  · exact ⟨{5, 75}, by decide, by decide⟩
  · exact ⟨{13}, by decide, by decide⟩
  · exact ⟨{1, 13}, by decide, by decide⟩
  · exact ⟨{3, 5, 75}, by decide, by decide⟩
  · exact ⟨{3, 13}, by decide, by decide⟩
private lemma R17_ok : ∀ d ∈ R17, d ∣ 16575 ∧ d < 16575 ∧ ¬ 17 ∣ d := by decide

private lemma sigmaPE_mul_le_succ (p d : ℕ) : sigmaPE p d * p ≤ sigmaPE p (d + 1) := by
  induction d with
  | zero => simp [sigmaPE]
  | succ d ih =>
    dsimp only [sigmaPE]
    calc (sigmaPE p d + p ^ (d + 1)) * p = sigmaPE p d * p + p ^ (d + 1 + 1) := by ring
      _ ≤ sigmaPE p (d + 1) + p ^ (d + 1 + 1) := Nat.add_le_add_right ih _

private lemma sigmaPE_mul_pow_le (p d k : ℕ) : sigmaPE p d * p ^ k ≤ sigmaPE p (d + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc sigmaPE p d * p ^ (k + 1) = (sigmaPE p d * p ^ k) * p := by ring
      _ ≤ sigmaPE p (d + k) * p := Nat.mul_le_mul_right p ih
      _ ≤ sigmaPE p (d + k + 1) := sigmaPE_mul_le_succ p (d + k)

private lemma sigmaPE_pos (p e : ℕ) : 1 ≤ sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => dsimp only [sigmaPE]; omega

private lemma sigmaPE_ge_two_top (q a : ℕ) (ha : 2 ≤ a) :
    q ^ a + q ^ (a - 1) + 1 ≤ sigmaPE q a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have h1 : 1 ≤ sigmaPE q b := sigmaPE_pos q b
  dsimp only [sigmaPE]
  have hsub : b + 2 - 1 = b + 1 := by omega
  have hadd : b + 1 + 1 = b + 2 := by omega
  rw [hsub, hadd]
  omega

private def hasSmallDiv (x : ℕ) : Bool :=
  (x % 3 == 0) || (x % 5 == 0) || (x % 7 == 0) || (x % 11 == 0) || (x % 13 == 0)

private lemma hasSmallDiv_false_of_prime {p : ℕ} (hp : p.Prime) (hgt : 13 < p) :
    hasSmallDiv p = false := by
  have h3 := prime_mod_ne_zero hp (by norm_num) (by omega : 3 < p)
  have h5 := prime_mod_ne_zero hp (by norm_num) (by omega : 5 < p)
  have h7 := prime_mod_ne_zero hp (by norm_num) (by omega : 7 < p)
  have h11 := prime_mod_ne_zero hp (by norm_num) (by omega : 11 < p)
  have h13 := prime_mod_ne_zero hp (by norm_num) hgt
  unfold hasSmallDiv
  simp [h3, h5, h7, h11, h13]

private def checkOddPrimes (L : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => if (x ∈ L) || hasSmallDiv x then checkOddPrimes L k (x + 2) else false

private lemma checkOddPrimes_sound (L : List ℕ) :
    ∀ (k x0 x : ℕ), checkOddPrimes L k x0 = true →
      x0 ≤ x → x < x0 + 2 * k → (x - x0) % 2 = 0 → hasSmallDiv x = false → x ∈ L
  | 0, _, _, _, hle, hlt, _, _ => by omega
  | k + 1, x0, x, hchk, hle, hlt, hpar, hsd => by
    unfold checkOddPrimes at hchk
    cases hok : ((x0 ∈ L) || hasSmallDiv x0) with
    | false => rw [hok] at hchk; simp at hchk
    | true =>
      rw [hok] at hchk; simp only [↓reduceIte] at hchk
      by_cases heq : x = x0
      · subst heq
        rw [hsd, Bool.or_false] at hok
        exact of_decide_eq_true hok
      · exact checkOddPrimes_sound L k (x0 + 2) x hchk (by omega) (by omega) (by omega) hsd



private def checkA4Ge2 (M3 s3 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, qpow, _ => decide (BOUND ≤ M3 * qpow)
  | k + 1, qpow, sig =>
    if BOUND ≤ M3 * qpow then true
    else if (s3 * sig == 2 * M3 * qpow + 2) || (s3 * sig == 2 * M3 * qpow + 10) then false
    else
      let nq := qpow * q
      checkA4Ge2 M3 s3 q k nq (sig + nq)

private lemma checkA4Ge2_sound (M3 s3 q : ℕ) (hq : 1 ≤ q) :
    ∀ (k a b : ℕ), checkA4Ge2 M3 s3 q k (q ^ a) (sigmaPE q a) = true →
      M3 * q ^ (a + b) < BOUND →
      s3 * sigmaPE q (a + b) ≠ 2 * M3 * q ^ (a + b) + 2 ∧
      s3 * sigmaPE q (a + b) ≠ 2 * M3 * q ^ (a + b) + 10
  | 0, a, b, hchk, hlt => by
    unfold checkA4Ge2 at hchk
    have hge : BOUND ≤ M3 * q ^ a := of_decide_eq_true hchk
    have hmono : M3 * q ^ a ≤ M3 * q ^ (a + b) :=
      Nat.mul_le_mul_left M3 (Nat.pow_le_pow_right hq (Nat.le_add_right a b))
    omega
  | k + 1, a, b, hchk, hlt => by
    unfold checkA4Ge2 at hchk
    by_cases hbig : BOUND ≤ M3 * q ^ a
    · have hmono : M3 * q ^ a ≤ M3 * q ^ (a + b) :=
        Nat.mul_le_mul_left M3 (Nat.pow_le_pow_right hq (Nat.le_add_right a b))
      omega
    · rw [if_neg hbig] at hchk
      cases heq : ((s3 * sigmaPE q a == 2 * M3 * q ^ a + 2) ||
          (s3 * sigmaPE q a == 2 * M3 * q ^ a + 10)) with
      | true => rw [heq] at hchk; simp at hchk
      | false =>
        rw [heq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        cases b with
        | zero =>
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at heq
          simpa using heq
        | succ b' =>
          have hpow : q ^ a * q = q ^ (a + 1) := by rw [pow_succ]
          have hsig : sigmaPE q a + q ^ (a + 1) = sigmaPE q (a + 1) := rfl
          rw [hpow, hsig] at hchk
          have hadd : a + (b' + 1) = (a + 1) + b' := by omega
          rw [hadd] at hlt ⊢
          exact checkA4Ge2_sound M3 s3 q hq k (a + 1) b' hchk hlt

private def p1List : List ℕ :=
  [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

private theorem p1List_ok : checkOddPrimes p1List 70 79 = true := by decide +kernel

private def hasSmallDiv23 (x : ℕ) : Bool :=
  (x % 3 == 0) || (x % 5 == 0) || (x % 7 == 0) || (x % 11 == 0) ||
  (x % 13 == 0) || (x % 17 == 0) || (x % 19 == 0) || (x % 23 == 0)

private lemma hasSmallDiv23_false_of_prime {p : ℕ} (hp : p.Prime) (hgt : 23 < p) :
    hasSmallDiv23 p = false := by
  have h3 := prime_mod_ne_zero hp (by norm_num) (by omega : 3 < p)
  have h5 := prime_mod_ne_zero hp (by norm_num) (by omega : 5 < p)
  have h7 := prime_mod_ne_zero hp (by norm_num) (by omega : 7 < p)
  have h11 := prime_mod_ne_zero hp (by norm_num) (by omega : 11 < p)
  have h13 := prime_mod_ne_zero hp (by norm_num) (by omega : 13 < p)
  have h17 := prime_mod_ne_zero hp (by norm_num) (by omega : 17 < p)
  have h19 := prime_mod_ne_zero hp (by norm_num) (by omega : 19 < p)
  have h23 := prime_mod_ne_zero hp (by norm_num) hgt
  unfold hasSmallDiv23
  simp [h3, h5, h7, h11, h13, h17, h19, h23]

private def badDiv (s : ℕ) : Bool :=
  (s % 3 == 0) || (s % 25 == 0) || (s % 13 == 0) || (s % 17 == 0) || (s % 43 == 0)

private def checkLeaf (M3 s3 p3 : ℕ) : Bool :=
  let p4_lo := p3 + 2
  if BOUND ≤ M3 * p4_lo then true
  else if 2 * M3 ≤ s3 then true
  else if badDiv s3 then true
  else
    let D3 := 2 * M3 - s3
    if 2 * M3 ≤ D3 * p4_lo then true
    else
      let ok2 :=
        if 2 < s3 && (s3 - 2) % D3 == 0 then
          let q := (s3 - 2) / D3
          !(p4_lo ≤ q && M3 * q < BOUND)
        else true
      let ok10 :=
        if 10 < s3 && (s3 - 10) % D3 == 0 then
          let q := (s3 - 10) / D3
          !(p4_lo ≤ q && M3 * q < BOUND)
        else true
      if !(ok2 && ok10) then false
      else
        let q2 := s3 / D3 + 1
        if p4_lo ≤ q2 && M3 * q2 * q2 < BOUND then
          checkA4Ge2 M3 s3 q2 8 (q2 * q2) (1 + q2 + q2 * q2)
        else true

private lemma checkLeaf_sound {M3 s3 p3 p4 a4 : ℕ}
    (hchk : checkLeaf M3 s3 p3 = true)
    (hp3_ge : 83 ≤ p3) (hp4_lo : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hlt : M3 * p4 ^ a4 < BOUND) (hdef : s3 < 2 * M3) (hbad3 : badDiv s3 = false)
    (hs3_gt10 : 10 < s3) (hab : 2 * (M3 * p4 ^ a4) < s3 * sigmaPE p4 a4) :
    s3 * sigmaPE p4 a4 ≠ 2 * (M3 * p4 ^ a4) + 2 ∧
    s3 * sigmaPE p4 a4 ≠ 2 * (M3 * p4 ^ a4) + 10 := by
  set p4_lo := p3 + 2
  set D3 := 2 * M3 - s3
  have hp4_ge85 : 85 ≤ p4 := by clear * - hp3_ge hp4_lo; omega
  have hp4_le_pow : p4 ≤ p4 ^ a4 := le_pow_of_pos (by clear * - hp4_ge85; omega) ha4
  have hlt_lo : M3 * p4_lo < BOUND :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M3 (le_trans hp4_lo hp4_le_pow)) hlt
  have hD3p4_lt : D3 * p4 < 2 * M3 := by
    have hsig_lt := sigmaPE_lt_mul p4 a4 (by clear * - hp4_ge85; omega)
    have hmul_lt : s3 * ((p4 - 1) * sigmaPE p4 a4) < s3 * (p4 * p4 ^ a4) :=
      Nat.mul_lt_mul_of_pos_left hsig_lt (by clear * - hs3_gt10; omega)
    have hab' : 2 * M3 * p4 ^ a4 < s3 * sigmaPE p4 a4 := by
      have : 2 * (M3 * p4 ^ a4) = 2 * M3 * p4 ^ a4 := by ring
      clear * - hab this; omega
    have h2m_pred := Nat.mul_lt_mul_of_pos_left hab' (by clear * - hp4_ge85; omega : 0 < p4 - 1)
    have hcomb : p4 ^ a4 * (2 * M3 * (p4 - 1)) < p4 ^ a4 * (s3 * p4) := by
      calc p4 ^ a4 * (2 * M3 * (p4 - 1)) = (p4 - 1) * (2 * M3 * p4 ^ a4) := by ring
        _ < (p4 - 1) * (s3 * sigmaPE p4 a4) := h2m_pred
        _ = s3 * ((p4 - 1) * sigmaPE p4 a4) := by ring
        _ < s3 * (p4 * p4 ^ a4) := hmul_lt
        _ = p4 ^ a4 * (s3 * p4) := by ring
    have hcancel : 2 * M3 * (p4 - 1) < s3 * p4 := Nat.lt_of_mul_lt_mul_left hcomb
    have hsub : 2 * M3 * (p4 - 1) + 2 * M3 = 2 * M3 * p4 := by
      calc 2 * M3 * (p4 - 1) + 2 * M3 = 2 * M3 * (p4 - 1 + 1) := by ring
        _ = 2 * M3 * p4 := by rw [Nat.sub_add_cancel (by clear * - hp4_ge85; omega)]
    have hD3_eq : D3 * p4 + s3 * p4 = 2 * M3 * p4 := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    clear * - hcancel hsub hD3_eq; omega
  have hD3_lo : D3 * p4_lo < 2 * M3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left D3 hp4_lo) hD3p4_lt
  unfold checkLeaf at hchk
  dsimp only at hchk
  change (if BOUND ≤ M3 * p4_lo then true
    else if 2 * M3 ≤ s3 then true
    else if badDiv s3 then true
    else if 2 * M3 ≤ D3 * p4_lo then true
    else
      let ok2 :=
        if 2 < s3 && (s3 - 2) % D3 == 0 then
          let q := (s3 - 2) / D3
          !(p4_lo ≤ q && M3 * q < BOUND)
        else true
      let ok10 :=
        if 10 < s3 && (s3 - 10) % D3 == 0 then
          let q := (s3 - 10) / D3
          !(p4_lo ≤ q && M3 * q < BOUND)
        else true
      if !(ok2 && ok10) then false
      else
        let q2 := s3 / D3 + 1
        if p4_lo ≤ q2 && M3 * q2 * q2 < BOUND then
          checkA4Ge2 M3 s3 q2 8 (q2 * q2) (1 + q2 + q2 * q2)
        else true) = true at hchk
  rw [if_neg (by clear * - hlt_lo; omega : ¬ BOUND ≤ M3 * p4_lo),
      if_neg (by clear * - hdef; omega : ¬ 2 * M3 ≤ s3),
      if_neg (by rw [hbad3]; decide),
      if_neg (by clear * - hD3_lo; omega : ¬ 2 * M3 ≤ D3 * p4_lo)] at hchk
  set ok2 :=
    if 2 < s3 && (s3 - 2) % D3 == 0 then
      let q := (s3 - 2) / D3
      !(p4_lo ≤ q && M3 * q < BOUND)
    else true
  set ok10 :=
    if 10 < s3 && (s3 - 10) % D3 == 0 then
      let q := (s3 - 10) / D3
      !(p4_lo ≤ q && M3 * q < BOUND)
    else true
  change (if !(ok2 && ok10) then false
    else
      let q2 := s3 / D3 + 1
      if p4_lo ≤ q2 && M3 * q2 * q2 < BOUND then
        checkA4Ge2 M3 s3 q2 8 (q2 * q2) (1 + q2 + q2 * q2)
      else true) = true at hchk
  have hok_both : (ok2 && ok10) = true := by
    cases h : (ok2 && ok10)
    · rw [h] at hchk; simp at hchk
    · rfl
  have hok2 : ok2 = true := (Bool.and_eq_true _ _).mp hok_both |>.1
  have hok10 : ok10 = true := (Bool.and_eq_true _ _).mp hok_both |>.2
  rw [hok_both] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases ha4_1 : a4 = 1
  · subst ha4_1
    have hsig1 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    rw [hsig1, pow_one]
    rw [pow_one] at hlt
    have hD3_pos : 0 < D3 := by clear * - hdef; omega
    have hD3_add : D3 * p4 + s3 * p4 = 2 * M3 * p4 := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    constructor
    · intro h2
      have hmul : D3 * p4 = s3 - 2 := by
        have h2' : s3 * p4 + s3 = 2 * M3 * p4 + 2 := by
          calc s3 * p4 + s3 = s3 * (p4 + 1) := by ring
            _ = 2 * (M3 * p4) + 2 := h2
            _ = 2 * M3 * p4 + 2 := by ring
        clear * - hD3_add h2' hs3_gt10; omega
      have hmod : (s3 - 2) % D3 = 0 := by rw [← hmul, Nat.mul_mod_right]
      have hdiv : (s3 - 2) / D3 = p4 := by rw [← hmul, Nat.mul_div_cancel_left p4 hD3_pos]
      dsimp only [ok2] at hok2
      have hcond : (2 < s3 && (s3 - 2) % D3 == 0) = true := by
        have hs2 : 2 < s3 := by clear * - hs3_gt10; omega
        simp [hs2, hmod]
      rw [if_pos hcond, hdiv] at hok2
      have hcond2 : (p4_lo ≤ p4 && M3 * p4 < BOUND) = true := by simp [hp4_lo, hlt]
      rw [hcond2] at hok2; simp at hok2
    · intro h10
      have hmul : D3 * p4 = s3 - 10 := by
        have h10' : s3 * p4 + s3 = 2 * M3 * p4 + 10 := by
          calc s3 * p4 + s3 = s3 * (p4 + 1) := by ring
            _ = 2 * (M3 * p4) + 10 := h10
            _ = 2 * M3 * p4 + 10 := by ring
        clear * - hD3_add h10' hs3_gt10; omega
      have hmod : (s3 - 10) % D3 = 0 := by rw [← hmul, Nat.mul_mod_right]
      have hdiv : (s3 - 10) / D3 = p4 := by rw [← hmul, Nat.mul_div_cancel_left p4 hD3_pos]
      dsimp only [ok10] at hok10
      have hcond : (10 < s3 && (s3 - 10) % D3 == 0) = true := by simp [hs3_gt10, hmod]
      rw [if_pos hcond, hdiv] at hok10
      have hcond2 : (p4_lo ≤ p4 && M3 * p4 < BOUND) = true := by simp [hp4_lo, hlt]
      rw [hcond2] at hok10; simp at hok10
  · have ha4_ge2 : 2 ≤ a4 := by clear * - ha4 ha4_1; omega
    have haux : ∀ δ, (δ = 2 ∨ δ = 10) → s3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + δ → False := by
      intro δ hδ hEq
      have hδ_le10 : δ ≤ 10 := by rcases hδ with rfl | rfl <;> omega
      have hlow : s3 < D3 * p4 := by
        have hsig_ge := sigmaPE_ge_two_top p4 a4 ha4_ge2
        have hmul_ge : s3 * (p4 ^ a4 + p4 ^ (a4 - 1) + 1) ≤ 2 * (M3 * p4 ^ a4) + δ := by
          rw [← hEq]; exact Nat.mul_le_mul_left s3 hsig_ge
        have hD3_pow : (D3 + s3) * p4 ^ a4 = 2 * (M3 * p4 ^ a4) := by
          rw [Nat.sub_add_cancel (le_of_lt hdef)]; ring
        have hpow_step : p4 ^ (a4 - 1) * p4 = p4 ^ a4 := by
          rw [← pow_succ, Nat.sub_add_cancel (by clear * - ha4; omega)]
        have hstrict : s3 * p4 ^ (a4 - 1) < (D3 * p4) * p4 ^ (a4 - 1) := by
          have h1 : (D3 * p4) * p4 ^ (a4 - 1) = D3 * p4 ^ a4 := by
            rw [mul_assoc, mul_comm p4, hpow_step]
          have h2 : s3 * (p4 ^ a4 + p4 ^ (a4 - 1) + 1) =
              s3 * p4 ^ a4 + s3 * p4 ^ (a4 - 1) + s3 := by ring
          have h3 : (D3 + s3) * p4 ^ a4 = D3 * p4 ^ a4 + s3 * p4 ^ a4 := by ring
          clear * - hmul_ge hD3_pow h1 h2 h3 hs3_gt10 hδ_le10; omega
        exact Nat.lt_of_mul_lt_mul_right hstrict
      have hhigh : D3 * (p4 - 1) < s3 := by
        have h1 : D3 * (p4 - 1) + D3 = D3 * p4 := by
          calc D3 * (p4 - 1) + D3 = D3 * (p4 - 1 + 1) := by ring
            _ = D3 * p4 := by rw [Nat.sub_add_cancel (by clear * - hp4_ge85; omega)]
        clear * - hD3p4_lt h1 hdef; omega
      have hp4_eq : p4 = s3 / D3 + 1 := by
        have hD3_pos : 0 < D3 := by clear * - hdef; omega
        have hdm := Nat.div_add_mod s3 D3
        have hmlt := Nat.mod_lt s3 hD3_pos
        set r := s3 / D3
        have hge : r + 1 ≤ p4 := by
          by_contra hlt'
          have hle : p4 ≤ r := by clear * - hlt'; omega
          have : D3 * p4 ≤ D3 * r := Nat.mul_le_mul_left D3 hle
          clear * - hlow hdm this; omega
        have hle : p4 ≤ r + 1 := by
          by_contra hgt'
          have h2 : r + 1 ≤ p4 - 1 := by clear * - hgt'; omega
          have h3 : D3 * (r + 1) ≤ D3 * (p4 - 1) := Nat.mul_le_mul_left D3 h2
          have h4 : D3 * (r + 1) = D3 * r + D3 := by ring
          clear * - hhigh hdm hmlt h3 h4; omega
        clear * - hge hle; omega
      have hsq_lt : M3 * p4 * p4 < BOUND := by
        have hpow2 : p4 * p4 ≤ p4 ^ a4 := by
          calc p4 * p4 = p4 ^ 2 := by ring
            _ ≤ p4 ^ a4 := Nat.pow_le_pow_right (by clear * - hp4_ge85; omega) ha4_ge2
        calc M3 * p4 * p4 = M3 * (p4 * p4) := by ring
          _ ≤ M3 * p4 ^ a4 := Nat.mul_le_mul_left M3 hpow2
          _ < BOUND := hlt
      have hchk' := hchk
      rw [← hp4_eq] at hchk'
      have hcond3 : (p4_lo ≤ p4 && M3 * p4 * p4 < BOUND) = true := by simp [hp4_lo, hsq_lt]
      rw [if_pos hcond3] at hchk'
      have hsq_eq : p4 * p4 = p4 ^ 2 := by ring
      have hsig2_eq : 1 + p4 + p4 ^ 2 = sigmaPE p4 2 := by simp [sigmaPE]
      rw [hsq_eq, hsig2_eq] at hchk'
      have hsound := checkA4Ge2_sound M3 s3 p4 (by clear * - hp4_ge85; omega) 8 2 (a4 - 2) hchk'
      have hadd : 2 + (a4 - 2) = a4 := by clear * - ha4_ge2; omega
      rw [hadd] at hsound
      have hEq' : s3 * sigmaPE p4 a4 = 2 * M3 * p4 ^ a4 + δ := by
        calc s3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + δ := hEq
          _ = 2 * M3 * p4 ^ a4 + δ := by ring
      obtain ⟨hne2, hne10⟩ := hsound hlt
      rcases hδ with rfl | rfl
      · exact hne2 hEq'
      · exact hne10 hEq'
    exact ⟨fun h2 => haux 2 (Or.inl rfl) h2, fun h10 => haux 10 (Or.inr rfl) h10⟩

private def walkPow (p minRest : ℕ) (body : ℕ → ℕ → Bool) (M0 s0 : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, ppow, _ => decide (BOUND ≤ M0 * ppow * minRest)
  | k + 1, ppow, psig =>
    let M := M0 * ppow
    if BOUND ≤ M * minRest then true
    else
      let s := s0 * psig
      if 2 * M ≤ s then true
      else if body M s then
        let np := ppow * p
        walkPow p minRest body M0 s0 k np (psig + np)
      else false

private lemma walkPow_sound (p minRest : ℕ) (body : ℕ → ℕ → Bool) (M0 s0 : ℕ) (hp : 1 ≤ p) :
    ∀ (k a e : ℕ), walkPow p minRest body M0 s0 k (p ^ a) (sigmaPE p a) = true →
      a ≤ e → M0 * p ^ e * minRest < BOUND →
      s0 * sigmaPE p e < 2 * (M0 * p ^ e) →
      body (M0 * p ^ e) (s0 * sigmaPE p e) = true
  | 0, a, e, hchk, hae, hlt, _ => by
    unfold walkPow at hchk
    have hge : BOUND ≤ M0 * p ^ a * minRest := of_decide_eq_true hchk
    have hmono : M0 * p ^ a * minRest ≤ M0 * p ^ e * minRest :=
      Nat.mul_le_mul_right minRest (Nat.mul_le_mul_left M0 (Nat.pow_le_pow_right hp hae))
    omega
  | k + 1, a, e, hchk, hae, hlt, hdef => by
    unfold walkPow at hchk
    dsimp only at hchk
    have hmono : M0 * p ^ a * minRest ≤ M0 * p ^ e * minRest :=
      Nat.mul_le_mul_right minRest (Nat.mul_le_mul_left M0 (Nat.pow_le_pow_right hp hae))
    have hlt_a : M0 * p ^ a * minRest < BOUND := lt_of_le_of_lt hmono hlt
    rw [if_neg (by omega : ¬ BOUND ≤ M0 * p ^ a * minRest)] at hchk
    have hdef_a : s0 * sigmaPE p a < 2 * (M0 * p ^ a) := by
      have hk := sigmaPE_mul_pow_le p a (e - a)
      rw [Nat.add_sub_of_le hae] at hk
      have hmul : (s0 * sigmaPE p a) * p ^ (e - a) < (2 * (M0 * p ^ a)) * p ^ (e - a) := by
        calc (s0 * sigmaPE p a) * p ^ (e - a) = s0 * (sigmaPE p a * p ^ (e - a)) := by ring
          _ ≤ s0 * sigmaPE p e := Nat.mul_le_mul_left s0 hk
          _ < 2 * (M0 * p ^ e) := hdef
          _ = 2 * (M0 * (p ^ a * p ^ (e - a))) := by rw [← pow_add, Nat.add_sub_of_le hae]
          _ = (2 * (M0 * p ^ a)) * p ^ (e - a) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    rw [if_neg (by omega : ¬ 2 * (M0 * p ^ a) ≤ s0 * sigmaPE p a)] at hchk
    cases hb : body (M0 * p ^ a) (s0 * sigmaPE p a) with
    | false => rw [hb] at hchk; simp at hchk
    | true =>
      rw [hb] at hchk; simp only [↓reduceIte] at hchk
      by_cases heq : a = e
      · subst heq; exact hb
      · have hpow : p ^ a * p = p ^ (a + 1) := by rw [pow_succ]
        have hsig : sigmaPE p a + p ^ (a + 1) = sigmaPE p (a + 1) := rfl
        rw [hpow, hsig] at hchk
        exact walkPow_sound p minRest body M0 s0 hp k (a + 1) e hchk (by omega) hlt hdef

private lemma sigmaPE_ge_succ_mul (p a : ℕ) (ha : 1 ≤ a) :
    (p + 1) * p ^ (a - 1) ≤ sigmaPE p a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hge : p ^ k ≤ sigmaPE p k := by
    cases k with
    | zero => simp [sigmaPE]
    | succ k' => dsimp only [sigmaPE]; omega
  dsimp only [sigmaPE]
  have h1 : (p + 1) * p ^ k = p ^ k + p ^ (k + 1) := by ring
  rw [h1]; omega

private def checkP3Loop (M2 s2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, p3 =>
    if BOUND ≤ M2 * p3 * (p3 + 2) then true
    else
      let ok :=
        if hasSmallDiv23 p3 then true
        else walkPow p3 (p3 + 2) (fun M3 s3 => checkLeaf M3 s3 p3) M2 s2 6 p3 (1 + p3)
      if ok then checkP3Loop M2 s2 steps (p3 + 2)
      else false

private lemma checkP3Loop_sound (M2 s2 : ℕ) :
    ∀ (steps p0 p3 : ℕ), checkP3Loop M2 s2 steps p0 = true →
      p0 ≤ p3 → p3 < p0 + 2 * steps → (p3 - p0) % 2 = 0 →
      M2 * p3 * (p3 + 2) < BOUND → hasSmallDiv23 p3 = false →
      walkPow p3 (p3 + 2) (fun M3 s3 => checkLeaf M3 s3 p3) M2 s2 6 p3 (1 + p3) = true
  | 0, _, _, _, hle, hlt, _, _, _ => by omega
  | steps + 1, p0, p3, hchk, hle, hlt, hpar, hblt, hsd => by
    unfold checkP3Loop at hchk
    have hmono : M2 * p0 * (p0 + 2) ≤ M2 * p3 * (p3 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M2 hle) (by clear * - hle; omega)
    have hblt0 : M2 * p0 * (p0 + 2) < BOUND := lt_of_le_of_lt hmono hblt
    rw [if_neg (by clear * - hblt0; omega : ¬ BOUND ≤ M2 * p0 * (p0 + 2))] at hchk
    dsimp only at hchk
    set ok := if hasSmallDiv23 p0 then true
      else walkPow p0 (p0 + 2) (fun M3 s3 => checkLeaf M3 s3 p0) M2 s2 6 p0 (1 + p0)
    have hok : ok = true := by
      cases h : ok
      · rw [h] at hchk; simp at hchk
      · rfl
    rw [if_pos hok] at hchk
    by_cases heq : p3 = p0
    · subst heq
      dsimp only [ok] at hok
      rw [hsd] at hok
      simpa using hok
    · exact checkP3Loop_sound M2 s2 steps (p0 + 2) p3 hchk
        (by clear * - hle heq hpar; omega) (by clear * - hlt; omega)
        (by clear * - hle heq hpar; omega) hblt hsd

private def checkM2 (p2 M2 s2 : ℕ) : Bool :=
  if badDiv s2 then true
  else
    let D2 := 2 * M2 - s2
    let raw := max (p2 + 2) (s2 / D2 + 1)
    let lo := if raw % 2 == 0 then raw + 1 else raw
    let hi := (41 * s2) / (20 * D2)
    if hi < lo then true
    else checkP3Loop M2 s2 ((hi - lo) / 2 + 1) lo

private lemma checkM2_sound {p2 M2 s2 p3 a3 p4 a4 : ℕ}
    (hchk : checkM2 p2 M2 s2 = true)
    (hp2_ge : 81 ≤ p2)
    (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp3_ge : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4_ge : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hM2_lt_s2 : M2 < s2) (hdef2 : s2 < 2 * M2)
    (hbad2 : badDiv s2 = false) (hbad3 : badDiv (s2 * sigmaPE p3 a3) = false)
    (hdef3 : s2 * sigmaPE p3 a3 < 2 * (M2 * p3 ^ a3))
    (hlt : M2 * p3 ^ a3 * p4 ^ a4 < BOUND)
    (hab : 2 * (M2 * p3 ^ a3 * p4 ^ a4) < s2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 ≠ 2 * (M2 * p3 ^ a3 * p4 ^ a4) + 2 ∧
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 ≠ 2 * (M2 * p3 ^ a3 * p4 ^ a4) + 10 := by
  set D2 := 2 * M2 - s2
  have hD2_pos : 0 < D2 := by clear * - hdef2; omega
  have hp3_ge83 : 83 ≤ p3 := by clear * - hp2_ge hp3_ge; omega
  have hp3_ge_s2 : s2 / D2 + 1 ≤ p3 := by
    have hsig_ge : (p3 + 1) * p3 ^ (a3 - 1) ≤ sigmaPE p3 a3 := sigmaPE_ge_succ_mul p3 a3 ha3
    have hpow : p3 * p3 ^ (a3 - 1) = p3 ^ a3 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha3]
    have hmul_lt : s2 * ((p3 + 1) * p3 ^ (a3 - 1)) < 2 * (M2 * (p3 * p3 ^ (a3 - 1))) := by
      calc s2 * ((p3 + 1) * p3 ^ (a3 - 1)) ≤ s2 * sigmaPE p3 a3 := Nat.mul_le_mul_left s2 hsig_ge
        _ < 2 * (M2 * p3 ^ a3) := hdef3
        _ = 2 * (M2 * (p3 * p3 ^ (a3 - 1))) := by rw [hpow]
    have hmul_lt2 : p3 ^ (a3 - 1) * (s2 * (p3 + 1)) < p3 ^ (a3 - 1) * (2 * M2 * p3) := by
      linarith
    have hcancel : s2 * (p3 + 1) < 2 * M2 * p3 := Nat.lt_of_mul_lt_mul_left hmul_lt2
    have hD2p3 : s2 < D2 * p3 := by
      have h1 : D2 * p3 + s2 * p3 = 2 * M2 * p3 := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef2)]
      have h2 : s2 * (p3 + 1) = s2 * p3 + s2 := by ring
      clear * - hcancel h1 h2; omega
    have hdm := Nat.div_add_mod s2 D2
    by_contra hlt'
    have hle : p3 ≤ s2 / D2 := by clear * - hlt'; omega
    have : D2 * p3 ≤ D2 * (s2 / D2) := Nat.mul_le_mul_left D2 hle
    clear * - hD2p3 hdm this; omega
  have hp3_le_hi : p3 ≤ (41 * s2) / (20 * D2) := by
    have h3 : (p3 - 1) * sigmaPE p3 a3 < p3 * p3 ^ a3 :=
      sigmaPE_lt_mul p3 a3 (by clear * - hp3_ge83; omega)
    have h4 : (p3 + 1) * sigmaPE p4 a4 < (p3 + 2) * p4 ^ a4 :=
      sigmaPE_le_ratio (q := p3 + 2) (by clear * - hp3_ge83; omega) hp4_ge
    have hm34 := Nat.mul_lt_mul_of_lt_of_lt h3 h4
    have hs2_pos : 0 < s2 := by clear * - hM2_lt_s2; omega
    have hmul_rhs := Nat.mul_lt_mul_of_pos_left hm34 hs2_pos
    have hmul_lhs := Nat.mul_lt_mul_of_pos_left hab
      (show 0 < (p3 - 1) * (p3 + 1) by
        exact Nat.mul_pos (by clear * - hp3_ge83; omega) (by clear * - hp3_ge83; omega))
    have hcomb : (p3 ^ a3 * p4 ^ a4) * (2 * M2 * ((p3 - 1) * (p3 + 1))) <
        (p3 ^ a3 * p4 ^ a4) * (s2 * (p3 * (p3 + 2))) := by
      calc (p3 ^ a3 * p4 ^ a4) * (2 * M2 * ((p3 - 1) * (p3 + 1)))
          = (p3 - 1) * (p3 + 1) * (2 * (M2 * p3 ^ a3 * p4 ^ a4)) := by ring
        _ < (p3 - 1) * (p3 + 1) * (s2 * sigmaPE p3 a3 * sigmaPE p4 a4) := hmul_lhs
        _ = s2 * (((p3 - 1) * sigmaPE p3 a3) * ((p3 + 1) * sigmaPE p4 a4)) := by ring
        _ < s2 * ((p3 * p3 ^ a3) * ((p3 + 2) * p4 ^ a4)) := hmul_rhs
        _ = (p3 ^ a3 * p4 ^ a4) * (s2 * (p3 * (p3 + 2))) := by ring
    have hcancel : 2 * M2 * ((p3 - 1) * (p3 + 1)) < s2 * (p3 * (p3 + 2)) :=
      Nat.lt_of_mul_lt_mul_left hcomb
    have hsq_id : (p3 - 1) * (p3 + 1) + 1 = p3 * p3 := by
      have h1 : (p3 - 1) + 1 = p3 := Nat.sub_add_cancel (by clear * - hp3_ge83; omega)
      clear * - h1; nlinarith
    have hD2_quad : D2 * (p3 * p3) < 2 * s2 * p3 + 2 * M2 := by
      have h1 : 2 * M2 * (p3 * p3) = 2 * M2 * ((p3 - 1) * (p3 + 1)) + 2 * M2 := by
        rw [← hsq_id]; ring
      have h2 : s2 * (p3 * (p3 + 2)) = s2 * (p3 * p3) + 2 * s2 * p3 := by ring
      have h3 : D2 * (p3 * p3) + s2 * (p3 * p3) = 2 * M2 * (p3 * p3) := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef2)]
      clear * - hcancel h1 h2 h3; omega
    have h20M : 20 * (2 * M2) < s2 * p3 := by clear * - hM2_lt_s2 hp3_ge83; nlinarith
    have hlin : p3 * (20 * D2 * p3) < p3 * (41 * s2) := by clear * - hD2_quad h20M; nlinarith
    have hlin2 : 20 * D2 * p3 < 41 * s2 := Nat.lt_of_mul_lt_mul_left hlin
    exact (Nat.le_div_iff_mul_le (by clear * - hD2_pos; omega)).mpr
      (by rw [mul_comm]; exact le_of_lt hlin2)
  unfold checkM2 at hchk
  rw [if_neg (by rw [hbad2]; decide)] at hchk
  dsimp only at hchk
  set raw := max (p2 + 2) (s2 / D2 + 1)
  set lo := if raw % 2 == 0 then raw + 1 else raw
  set hi := (41 * s2) / (20 * D2)
  have hraw_le : raw ≤ p3 := max_le hp3_ge hp3_ge_s2
  have hlo_le : lo ≤ p3 := by
    rcases hp3_odd with ⟨k, hk⟩
    dsimp only [lo]
    split_ifs with h0
    · have : raw % 2 = 0 := by simpa using h0
      clear * - hraw_le hk this; omega
    · exact hraw_le
  have hlo_odd : lo % 2 = 1 := by
    dsimp only [lo]
    split_ifs with h0
    · have : raw % 2 = 0 := by simpa using h0
      clear * - this; omega
    · have : raw % 2 ≠ 0 := by simpa using h0
      clear * - this; omega
  have hpar : (p3 - lo) % 2 = 0 := by
    rcases hp3_odd with ⟨k, hk⟩
    clear * - hlo_le hlo_odd hk; omega
  have hnot_lt : ¬ hi < lo := by clear * - hlo_le hp3_le_hi; omega
  rw [if_neg hnot_lt] at hchk
  have hblt3 : M2 * p3 * (p3 + 2) < BOUND := by
    have h3 : p3 ≤ p3 ^ a3 := le_pow_of_pos (by clear * - hp3_ge83; omega) ha3
    have h4 : p3 + 2 ≤ p4 ^ a4 := le_trans hp4_ge (le_pow_of_pos (by clear * - hp3_ge83 hp4_ge; omega) ha4)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2 h3) h4) hlt
  have hwalk := checkP3Loop_sound M2 s2 ((hi - lo) / 2 + 1) lo p3 hchk hlo_le
    (by clear * - hlo_le hp3_le_hi hpar; omega) hpar hblt3
    (hasSmallDiv23_false_of_prime hp3_p (by clear * - hp3_ge83; omega))
  have hwalk' : walkPow p3 (p3 + 2) (fun M3 s3 => checkLeaf M3 s3 p3) M2 s2 6 (p3 ^ 1) (sigmaPE p3 1) = true := by
    simpa [pow_one, sigmaPE] using hwalk
  have hblt4 : M2 * p3 ^ a3 * (p3 + 2) < BOUND :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp4_ge (le_pow_of_pos (by clear * - hp3_ge83 hp4_ge; omega) ha4))) hlt
  have hleaf := walkPow_sound p3 (p3 + 2) (fun M3 s3 => checkLeaf M3 s3 p3) M2 s2
    (by clear * - hp3_ge83; omega) 6 1 a3 hwalk' ha3 hblt4 hdef3
  have hs3_gt10 : 10 < s2 * sigmaPE p3 a3 := by
    have hsig_ge : p3 ≤ sigmaPE p3 a3 := by
      have hp_le : p3 ≤ p3 ^ a3 := le_pow_of_pos (by clear * - hp3_ge83; omega) ha3
      have hpow_le : p3 ^ a3 ≤ sigmaPE p3 a3 := by
        obtain ⟨k, rfl⟩ : ∃ k, a3 = k + 1 := ⟨a3 - 1, by clear * - ha3; omega⟩
        dsimp only [sigmaPE]; omega
      clear * - hp_le hpow_le; omega
    have hs2_pos : 1 ≤ s2 := by clear * - hM2_lt_s2; omega
    have h83 : 1 * 83 ≤ s2 * sigmaPE p3 a3 := Nat.mul_le_mul hs2_pos (le_trans hp3_ge83 hsig_ge)
    clear * - h83; omega
  exact checkLeaf_sound hleaf hp3_ge83 hp4_ge ha4 hlt hdef3 hbad3 hs3_gt10 hab

private def checkP2Loop (M1 s1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, p2 =>
    if BOUND ≤ M1 * p2 * (p2 + 2) * (p2 + 4) then true
    else
      let ok :=
        if hasSmallDiv23 p2 then true
        else walkPow p2 ((p2 + 2) * (p2 + 4)) (fun M2 s2 => checkM2 p2 M2 s2) M1 s1 6 p2 (1 + p2)
      if ok then checkP2Loop M1 s1 steps (p2 + 2)
      else false

private lemma checkP2Loop_sound (M1 s1 : ℕ) :
    ∀ (steps p0 p2 : ℕ), checkP2Loop M1 s1 steps p0 = true →
      p0 ≤ p2 → p2 < p0 + 2 * steps → (p2 - p0) % 2 = 0 →
      M1 * p2 * (p2 + 2) * (p2 + 4) < BOUND → hasSmallDiv23 p2 = false →
      walkPow p2 ((p2 + 2) * (p2 + 4)) (fun M2 s2 => checkM2 p2 M2 s2) M1 s1 6 p2 (1 + p2) = true
  | 0, _, _, _, hle, hlt, _, _, _ => by omega
  | steps + 1, p0, p2, hchk, hle, hlt, hpar, hblt, hsd => by
    unfold checkP2Loop at hchk
    have hmono : M1 * p0 * (p0 + 2) * (p0 + 4) ≤ M1 * p2 * (p2 + 2) * (p2 + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hle) (by clear * - hle; omega))
        (by clear * - hle; omega)
    have hblt0 : M1 * p0 * (p0 + 2) * (p0 + 4) < BOUND := lt_of_le_of_lt hmono hblt
    rw [if_neg (by clear * - hblt0; omega : ¬ BOUND ≤ M1 * p0 * (p0 + 2) * (p0 + 4))] at hchk
    dsimp only at hchk
    set ok := if hasSmallDiv23 p0 then true
      else walkPow p0 ((p0 + 2) * (p0 + 4)) (fun M2 s2 => checkM2 p0 M2 s2) M1 s1 6 p0 (1 + p0)
    have hok : ok = true := by
      cases h : ok
      · rw [h] at hchk; simp at hchk
      · rfl
    rw [if_pos hok] at hchk
    by_cases heq : p2 = p0
    · subst heq
      dsimp only [ok] at hok
      rw [hsd] at hok
      simpa using hok
    · exact checkP2Loop_sound M1 s1 steps (p0 + 2) p2 hchk
        (by clear * - hle heq hpar; omega) (by clear * - hlt; omega)
        (by clear * - hle heq hpar; omega) hblt hsd

private def checkM1 (p1 M1 s1 : ℕ) : Bool :=
  if badDiv s1 then true
  else
    let D1 := 2 * M1 - s1
    let raw := max (p1 + 2) (s1 / D1 + 1)
    let lo := if raw % 2 == 0 then raw + 1 else raw
    let hi := (31 * s1) / (10 * D1)
    if hi < lo then true
    else checkP2Loop M1 s1 ((hi - lo) / 2 + 1) lo

private lemma checkM1_sound {p1 M1 s1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hchk : checkM1 p1 M1 s1 = true)
    (hp1_ge : 79 ≤ p1)
    (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp2_ge : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp3_ge : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4_ge : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hM1_lt_s1 : M1 < s1) (hdef1 : s1 < 2 * M1)
    (hbad1 : badDiv s1 = false)
    (hbad2 : badDiv (s1 * sigmaPE p2 a2) = false)
    (hbad3 : badDiv (s1 * sigmaPE p2 a2 * sigmaPE p3 a3) = false)
    (hM2_lt_s2 : M1 * p2 ^ a2 < s1 * sigmaPE p2 a2)
    (hdef2 : s1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2))
    (hdef3 : s1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (M1 * p2 ^ a2 * p3 ^ a3))
    (hlt : M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < BOUND)
    (hab : 2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 ≠ 2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∧
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 ≠ 2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 10 := by
  set D1 := 2 * M1 - s1
  have hD1_pos : 0 < D1 := by clear * - hdef1; omega
  have hp2_ge81 : 81 ≤ p2 := by clear * - hp1_ge hp2_ge; omega
  have hp2_ge_s1 : s1 / D1 + 1 ≤ p2 := by
    have hsig_ge : (p2 + 1) * p2 ^ (a2 - 1) ≤ sigmaPE p2 a2 := sigmaPE_ge_succ_mul p2 a2 ha2
    have hpow : p2 * p2 ^ (a2 - 1) = p2 ^ a2 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha2]
    have hmul_lt : s1 * ((p2 + 1) * p2 ^ (a2 - 1)) < 2 * (M1 * (p2 * p2 ^ (a2 - 1))) := by
      calc s1 * ((p2 + 1) * p2 ^ (a2 - 1)) ≤ s1 * sigmaPE p2 a2 := Nat.mul_le_mul_left s1 hsig_ge
        _ < 2 * (M1 * p2 ^ a2) := hdef2
        _ = 2 * (M1 * (p2 * p2 ^ (a2 - 1))) := by rw [hpow]
    have hmul_lt2 : p2 ^ (a2 - 1) * (s1 * (p2 + 1)) < p2 ^ (a2 - 1) * (2 * M1 * p2) := by
      linarith
    have hcancel : s1 * (p2 + 1) < 2 * M1 * p2 := Nat.lt_of_mul_lt_mul_left hmul_lt2
    have hD1p2 : s1 < D1 * p2 := by
      have h1 : D1 * p2 + s1 * p2 = 2 * M1 * p2 := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef1)]
      have h2 : s1 * (p2 + 1) = s1 * p2 + s1 := by ring
      clear * - hcancel h1 h2; omega
    have hdm := Nat.div_add_mod s1 D1
    by_contra hlt'
    have hle : p2 ≤ s1 / D1 := by clear * - hlt'; omega
    have : D1 * p2 ≤ D1 * (s1 / D1) := Nat.mul_le_mul_left D1 hle
    clear * - hD1p2 hdm this; omega
  have hp2_le_hi : p2 ≤ (31 * s1) / (10 * D1) := by
    have h2 : (p2 - 1) * sigmaPE p2 a2 < p2 * p2 ^ a2 :=
      sigmaPE_lt_mul p2 a2 (by clear * - hp2_ge81; omega)
    have h3 : (p2 + 1) * sigmaPE p3 a3 < (p2 + 2) * p3 ^ a3 :=
      sigmaPE_le_ratio (q := p2 + 2) (by clear * - hp2_ge81; omega) hp3_ge
    have h4 : (p2 + 3) * sigmaPE p4 a4 < (p2 + 4) * p4 ^ a4 :=
      sigmaPE_le_ratio (q := p2 + 4) (by clear * - hp2_ge81; omega) (by clear * - hp3_ge hp4_ge; omega)
    have hm23 := Nat.mul_lt_mul_of_lt_of_lt h2 h3
    have hm234 := Nat.mul_lt_mul_of_lt_of_lt hm23 h4
    have hs1_pos : 0 < s1 := by clear * - hM1_lt_s1; omega
    have hmul_rhs := Nat.mul_lt_mul_of_pos_left hm234 hs1_pos
    have hpos_p : 0 < (p2 - 1) * (p2 + 1) * (p2 + 3) := by
      have a : 0 < p2 - 1 := by clear * - hp2_ge81; omega
      have b : 0 < p2 + 1 := by omega
      have c : 0 < p2 + 3 := by omega
      positivity
    have hmul_lhs := Nat.mul_lt_mul_of_pos_left hab hpos_p
    have hcomb : (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * M1 * ((p2 - 1) * (p2 + 1) * (p2 + 3))) <
        (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (s1 * (p2 * (p2 + 2) * (p2 + 4))) := by
      calc (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * M1 * ((p2 - 1) * (p2 + 1) * (p2 + 3)))
          = (p2 - 1) * (p2 + 1) * (p2 + 3) * (2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
        _ < (p2 - 1) * (p2 + 1) * (p2 + 3) * (s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := hmul_lhs
        _ = s1 * (((p2 - 1) * sigmaPE p2 a2) * ((p2 + 1) * sigmaPE p3 a3) * ((p2 + 3) * sigmaPE p4 a4)) := by ring
        _ < s1 * ((p2 * p2 ^ a2) * ((p2 + 2) * p3 ^ a3) * ((p2 + 4) * p4 ^ a4)) := hmul_rhs
        _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (s1 * (p2 * (p2 + 2) * (p2 + 4))) := by ring
    have hcancel : 2 * M1 * ((p2 - 1) * (p2 + 1) * (p2 + 3)) < s1 * (p2 * (p2 + 2) * (p2 + 4)) :=
      Nat.lt_of_mul_lt_mul_left hcomb
    have hcub_id : (p2 - 1) * (p2 + 1) * (p2 + 3) + (p2 + 3) = p2 * (p2 * p2 + 3 * p2) := by
      have h1 : (p2 - 1) + 1 = p2 := Nat.sub_add_cancel (by clear * - hp2_ge81; omega)
      clear * - h1; nlinarith
    have hD1_cub : D1 * (p2 * (p2 * p2 + 3 * p2)) < s1 * (3 * p2 * p2 + 8 * p2) + 2 * M1 * (p2 + 3) := by
      have h1 : 2 * M1 * (p2 * (p2 * p2 + 3 * p2)) =
          2 * M1 * ((p2 - 1) * (p2 + 1) * (p2 + 3)) + 2 * M1 * (p2 + 3) := by
        rw [← hcub_id]; ring
      have h2 : s1 * (p2 * (p2 + 2) * (p2 + 4)) =
          s1 * (p2 * (p2 * p2 + 3 * p2)) + s1 * (3 * p2 * p2 + 8 * p2) := by ring
      have h3 : D1 * (p2 * (p2 * p2 + 3 * p2)) + s1 * (p2 * (p2 * p2 + 3 * p2)) =
          2 * M1 * (p2 * (p2 * p2 + 3 * p2)) := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef1)]
      clear * - hcancel h1 h2 h3; omega
    have hpoly : 10 * (3 * p2 * p2 + 10 * p2 + 6) < 31 * (p2 * p2 + 3 * p2) := by
      clear * - hp2_ge81; nlinarith
    have hlin : (p2 * p2 + 3 * p2) * (10 * D1 * p2) < (p2 * p2 + 3 * p2) * (31 * s1) := by
      have hM_lt : 2 * M1 * (p2 + 3) < 2 * s1 * (p2 + 3) :=
        Nat.mul_lt_mul_of_pos_right (by clear * - hM1_lt_s1; omega) (by omega)
      have hstep : 10 * D1 * (p2 * (p2 * p2 + 3 * p2)) < s1 * (10 * (3 * p2 * p2 + 10 * p2 + 6)) := by
        clear * - hD1_cub hM_lt; linarith
      have hstep2 : s1 * (10 * (3 * p2 * p2 + 10 * p2 + 6)) < s1 * (31 * (p2 * p2 + 3 * p2)) :=
        Nat.mul_lt_mul_of_pos_left hpoly hs1_pos
      clear * - hstep hstep2; linarith
    have hlin2 : 10 * D1 * p2 < 31 * s1 := Nat.lt_of_mul_lt_mul_left hlin
    exact (Nat.le_div_iff_mul_le (by clear * - hD1_pos; omega)).mpr
      (by rw [mul_comm]; exact le_of_lt hlin2)
  unfold checkM1 at hchk
  rw [if_neg (by rw [hbad1]; decide)] at hchk
  dsimp only at hchk
  set raw := max (p1 + 2) (s1 / D1 + 1)
  set lo := if raw % 2 == 0 then raw + 1 else raw
  set hi := (31 * s1) / (10 * D1)
  have hraw_le : raw ≤ p2 := max_le hp2_ge hp2_ge_s1
  have hlo_le : lo ≤ p2 := by
    rcases hp2_odd with ⟨k, hk⟩
    dsimp only [lo]
    split_ifs with h0
    · have : raw % 2 = 0 := by simpa using h0
      clear * - hraw_le hk this; omega
    · exact hraw_le
  have hlo_odd : lo % 2 = 1 := by
    dsimp only [lo]
    split_ifs with h0
    · have : raw % 2 = 0 := by simpa using h0
      clear * - this; omega
    · have : raw % 2 ≠ 0 := by simpa using h0
      clear * - this; omega
  have hpar : (p2 - lo) % 2 = 0 := by
    rcases hp2_odd with ⟨k, hk⟩
    clear * - hlo_le hlo_odd hk; omega
  have hnot_lt : ¬ hi < lo := by clear * - hlo_le hp2_le_hi; omega
  rw [if_neg hnot_lt] at hchk
  have hblt2 : M1 * p2 * (p2 + 2) * (p2 + 4) < BOUND := by
    have h2 : p2 ≤ p2 ^ a2 := le_pow_of_pos (by clear * - hp2_ge81; omega) ha2
    have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp3_ge (le_pow_of_pos (by clear * - hp2_ge81 hp3_ge; omega) ha3)
    have h4 : p2 + 4 ≤ p4 ^ a4 := le_trans (by clear * - hp3_ge hp4_ge; omega)
      (le_pow_of_pos (by clear * - hp2_ge81 hp3_ge hp4_ge; omega) ha4)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h2) h3) h4) hlt
  have hwalk := checkP2Loop_sound M1 s1 ((hi - lo) / 2 + 1) lo p2 hchk hlo_le
    (by clear * - hlo_le hp2_le_hi hpar; omega) hpar hblt2
    (hasSmallDiv23_false_of_prime hp2_p (by clear * - hp2_ge81; omega))
  have hwalk' : walkPow p2 ((p2 + 2) * (p2 + 4)) (fun M2 s2 => checkM2 p2 M2 s2) M1 s1 6 (p2 ^ 1) (sigmaPE p2 1) = true := by
    simpa [pow_one, sigmaPE] using hwalk
  have hblt2' : M1 * p2 ^ a2 * ((p2 + 2) * (p2 + 4)) < BOUND := by
    have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp3_ge (le_pow_of_pos (by clear * - hp2_ge81 hp3_ge; omega) ha3)
    have h4 : p2 + 4 ≤ p4 ^ a4 := le_trans (by clear * - hp3_ge hp4_ge; omega)
      (le_pow_of_pos (by clear * - hp2_ge81 hp3_ge hp4_ge; omega) ha4)
    have hle : M1 * p2 ^ a2 * ((p2 + 2) * (p2 + 4)) ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc M1 * p2 ^ a2 * ((p2 + 2) * (p2 + 4)) = M1 * p2 ^ a2 * (p2 + 2) * (p2 + 4) := by ring
        _ ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4
    exact lt_of_le_of_lt hle hlt
  have hchk2 := walkPow_sound p2 ((p2 + 2) * (p2 + 4)) (fun M2 s2 => checkM2 p2 M2 s2) M1 s1
    (by clear * - hp2_ge81; omega) 6 1 a2 hwalk' ha2 hblt2' hdef2
  exact checkM2_sound hchk2 hp2_ge81 hp3_p hp3_odd hp3_ge ha3 hp4_ge ha4
    hM2_lt_s2 hdef2 hbad2 hbad3 hdef3 hlt hab

/- Four tiny `decide +kernel` shards for `Δ ∈ {2, 10}` (`1,936` active leaves total) -/

private def checkM43 (M43 s43 : ℕ) : Bool :=
  if badDiv s43 then true
  else p1List.all fun p1 =>
    if s43 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤
        2 * M43 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
    else walkPow p1 ((p1 + 2) * (p1 + 4) * (p1 + 6)) (fun M1 s1 => checkM1 p1 M1 s1) M43 s43 6 p1 (1 + p1)

private def checkE5 (e5 : ℕ) : Bool :=
  let M5 := 3 * 5 ^ e5
  let s5 := 4 * sigmaPE 5 e5
  if badDiv s5 then true
  else
    walkPow 13 (17 * 43 * 79 * 81 * 83 * 85)
      (fun M13 s13 =>
        if badDiv s13 then true
        else walkPow 17 (43 * 79 * 81 * 83 * 85)
          (fun M17 s17 =>
            if badDiv s17 then true
            else walkPow 43 (79 * 81 * 83 * 85) checkM43 M17 s17 6 43 44)
          M13 s13 8 17 18)
      M5 s5 8 13 14

private theorem shard_2 : checkE5 2 = true := by decide +kernel
private theorem shard_4 : checkE5 4 = true := by decide +kernel
private theorem shard_6 : checkE5 6 = true := by decide +kernel
private theorem shard_rest : ([3, 5, 7, 8, 9, 10, 11, 12] : List ℕ).all checkE5 = true := by decide +kernel

private lemma checkE5_ok {e5 : ℕ} (he5 : 2 ≤ e5) (he5_le : e5 ≤ 12) :
    checkE5 e5 = true := by
  have h : e5 = 2 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 ∈ ([3, 5, 7, 8, 9, 10, 11, 12] : List ℕ) := by
    have hcases : e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 5 ∨ e5 = 6 ∨ e5 = 7 ∨
        e5 = 8 ∨ e5 = 9 ∨ e5 = 10 ∨ e5 = 11 ∨ e5 = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
  rcases h with rfl | rfl | rfl | hmem
  · exact shard_2
  · exact shard_4
  · exact shard_6
  · exact List.all_eq_true.mp shard_rest e5 hmem

/- ### Part 4: Symbolic `Δ ≥ 28` closure (`covers_M17`, `ratio_bounds`, `lift_to_M3`, `close_ge28_from_M3`) -/

private lemma covers_M17 (e5 e13 e17 : ℕ) (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he17 : 1 ≤ e17) :
    Covers (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17) 28
      (14645 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 17 ^ (e17 - 1)) := by
  have hR5_sum : ∑ d ∈ R5, d = 17 := by decide
  have h5 : Covers (16575 * 5 ^ (e5 - 2)) 28 (5 ^ (e5 - 2) * 14645) :=
    covers_mul_res (e5 - 2) (by decide) covers_16575 R5_ok R5_res (by omega)
  have h5_pos : 0 < 5 ^ (e5 - 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hU5_ge : 14645 ≤ 5 ^ (e5 - 2) * 14645 := Nat.le_mul_of_pos_left 14645 h5_pos
  have hR13_sum : ∑ d ∈ R13, d = 94 := by decide
  have h13 : Covers ((16575 * 5 ^ (e5 - 2)) * 13 ^ (e13 - 1)) 28
      (13 ^ (e13 - 1) * (5 ^ (e5 - 2) * 14645)) :=
    covers_mul_res (e13 - 1) (by decide) h5
      (fun d hd => by
        have h0 := R13_ok d hd
        exact ⟨dvd_mul_of_dvd_left h0.1 _,
          lt_of_lt_of_le h0.2.1 (Nat.le_mul_of_pos_right 16575 h5_pos), h0.2.2⟩)
      R13_res (by omega)
  have h13_pos : 0 < 13 ^ (e13 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have h513_pos : 0 < 5 ^ (e5 - 2) * 13 ^ (e13 - 1) := Nat.mul_pos h5_pos h13_pos
  have hU13_ge : 14645 ≤ 13 ^ (e13 - 1) * (5 ^ (e5 - 2) * 14645) :=
    le_trans hU5_ge (Nat.le_mul_of_pos_left _ h13_pos)
  have hR17_sum : ∑ d ∈ R17, d = 97 := by decide
  have h17 : Covers (((16575 * 5 ^ (e5 - 2)) * 13 ^ (e13 - 1)) * 17 ^ (e17 - 1)) 28
      (17 ^ (e17 - 1) * (13 ^ (e13 - 1) * (5 ^ (e5 - 2) * 14645))) :=
    covers_mul_res (e17 - 1) (by decide) h13
      (fun d hd => by
        have h0 := R17_ok d hd
        have hmul : 16575 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) =
            16575 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1)) := by ring
        rw [hmul]
        exact ⟨dvd_mul_of_dvd_left h0.1 _,
          lt_of_lt_of_le h0.2.1 (Nat.le_mul_of_pos_right 16575 h513_pos), h0.2.2⟩)
      R17_res (by omega)
  have hm_eq : 16575 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 17 ^ (e17 - 1) =
      3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 := by
    have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by
      rw [← pow_add, Nat.add_sub_of_le he5]
    have hp13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he13]
    have hp17 : 17 * 17 ^ (e17 - 1) = 17 ^ e17 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he17]
    calc 16575 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 17 ^ (e17 - 1)
        = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e13 - 1)) * (17 * 17 ^ (e17 - 1)) := by ring
      _ = 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 := by rw [hp5, hp13, hp17]
  have hU_eq : 17 ^ (e17 - 1) * (13 ^ (e13 - 1) * (5 ^ (e5 - 2) * 14645)) =
      14645 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 17 ^ (e17 - 1) := by ring
  rw [hm_eq, hU_eq] at h17
  exact h17

private lemma ratio_bounds
    {M43 sM43 p1 a1 p2 a2 p3 a3 p4 a4 n sn : ℕ}
    (hp1_ge : 79 ≤ p1) (hp2_ge : p1 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hn_eq : n = M43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsn_eq : sn = sM43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hratio_M43 : 24192 * sM43 < 47515 * M43)
    (hab : 2 * n < sn) :
    p1 ≤ 218 ∧ 2 * sn < 5 * n := by
  have hratio_n : ∀ {q1 q2 q3 q4 : ℕ}, 2 ≤ q1 → q1 ≤ p1 → 2 ≤ q2 → q2 ≤ p2 →
      2 ≤ q3 → q3 ≤ p3 → 2 ≤ q4 → q4 ≤ p4 →
      24192 * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * sn < 47515 * q1 * q2 * q3 * q4 * n := by
    intro q1 q2 q3 q4 hq1 hp1q hq2 hp2q hq3 hp3q hq4 hp4q
    have h1 : (q1 - 1) * sigmaPE p1 a1 < q1 * p1 ^ a1 := sigmaPE_le_ratio hq1 hp1q
    have h2 : (q2 - 1) * sigmaPE p2 a2 < q2 * p2 ^ a2 := sigmaPE_le_ratio hq2 hp2q
    have h3 : (q3 - 1) * sigmaPE p3 a3 < q3 * p3 ^ a3 := sigmaPE_le_ratio hq3 hp3q
    have h4 : (q4 - 1) * sigmaPE p4 a4 < q4 * p4 ^ a4 := sigmaPE_le_ratio hq4 hp4q
    have hm1 := Nat.mul_lt_mul_of_lt_of_lt hratio_M43 h1
    have hm2 := Nat.mul_lt_mul_of_lt_of_lt hm1 h2
    have hm3 := Nat.mul_lt_mul_of_lt_of_lt hm2 h3
    have hm4 := Nat.mul_lt_mul_of_lt_of_lt hm3 h4
    calc 24192 * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * sn
        = (((24192 * sM43) * ((q1 - 1) * sigmaPE p1 a1)) *
            ((q2 - 1) * sigmaPE p2 a2)) * ((q3 - 1) * sigmaPE p3 a3) *
            ((q4 - 1) * sigmaPE p4 a4) := by rw [hsn_eq]; ring
      _ < (((47515 * M43) * (q1 * p1 ^ a1)) * (q2 * p2 ^ a2)) * (q3 * p3 ^ a3) *
            (q4 * p4 ^ a4) := hm4
      _ = 47515 * q1 * q2 * q3 * q4 * n := by rw [hn_eq]; ring
  have hp1_le : p1 ≤ 218 := by
    by_contra hgt
    have h := hratio_n (q1 := 219) (q2 := 221) (q3 := 223) (q4 := 225)
      (by decide) (by omega) (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hbound : 47515 * 219 * 221 * 223 * 225 ≤ 2 * (24192 * 218 * 220 * 222 * 224) := by norm_num
    have h2n : 2 * (24192 * 218 * 220 * 222 * 224) * n < (24192 * 218 * 220 * 222 * 224) * sn := by
      have := Nat.mul_lt_mul_of_pos_left hab (show 0 < 24192 * 218 * 220 * 222 * 224 by norm_num)
      linarith
    have hle : 47515 * 219 * 221 * 223 * 225 * n ≤ 2 * (24192 * 218 * 220 * 222 * 224) * n :=
      Nat.mul_le_mul_right n hbound
    clear * - h h2n hle; omega
  have hsn_lt : 2 * sn < 5 * n := by
    have h := hratio_n (q1 := 79) (q2 := 81) (q3 := 83) (q4 := 85)
      (by decide) hp1_ge (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hbound : 2 * (47515 * 79 * 81 * 83 * 85) ≤ 5 * (24192 * 78 * 80 * 82 * 84) := by norm_num
    have hmul : (24192 * 78 * 80 * 82 * 84) * (2 * sn) < (24192 * 78 * 80 * 82 * 84) * (5 * n) := by
      calc (24192 * 78 * 80 * 82 * 84) * (2 * sn)
          = 2 * (24192 * 78 * 80 * 82 * 84 * sn) := by ring
        _ < 2 * (47515 * 79 * 81 * 83 * 85 * n) := Nat.mul_lt_mul_of_pos_left h (by decide)
        _ = (2 * (47515 * 79 * 81 * 83 * 85)) * n := by ring
        _ ≤ (5 * (24192 * 78 * 80 * 82 * 84)) * n := Nat.mul_le_mul_right n hbound
        _ = (24192 * 78 * 80 * 82 * 84) * (5 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hp1_le, hsn_lt⟩

private lemma lift_to_M3
    {e5 e13 e17 e43 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he17 : 1 ≤ e17) (he43 : 1 ≤ e43)
    (hp1_p : p1.Prime) (hp1_ge : 79 ≤ p1) (hp1_le : p1 ≤ 218) (ha1 : 1 ≤ a1)
    (hp2_p : p2.Prime) (hp2_ge : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3_p : p3.Prime) (hp3_ge : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4_ge : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_lt : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < BOUND) :
    ∃ U3, Covers (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) 28 U3 ∧
      128876 * (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) ≤ 142545 * U3 ∧
      355079155200 ≤ U3 := by
  let M17 := 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17
  let M43 := M17 * 43 ^ e43
  let M1 := M43 * p1 ^ a1
  let M2 := M1 * p2 ^ a2
  let M3 := M2 * p3 ^ a3
  have hp3_pr : (3 : ℕ).Prime := by decide
  have hp5_pr : (5 : ℕ).Prime := by decide
  have hp13_pr : (13 : ℕ).Prime := by decide
  have hp17_pr : (17 : ℕ).Prime := by decide
  have hp43_pr : (43 : ℕ).Prime := by decide
  have hcop_M17 : ∀ q, q.Prime → 17 < q → M17.Coprime q := fun q hq hlt => by
    have h3 := prime_coprime_of_lt hp3_pr hq (by omega)
    have h5 := prime_coprime_of_lt hp5_pr hq (by omega)
    have h13 := prime_coprime_of_lt hp13_pr hq (by omega)
    have h17 := prime_coprime_of_lt hp17_pr hq hlt
    exact (((h3.mul_left (h5.pow_left e5)).mul_left (h13.pow_left e13)).mul_left (h17.pow_left e17))
  have hcop_M43 : ∀ q, q.Prime → 43 < q → M43.Coprime q := fun q hq hlt =>
    (hcop_M17 q hq (by omega)).mul_left ((prime_coprime_of_lt hp43_pr hq hlt).pow_left e43)
  have hcop_M1 : ∀ q, q.Prime → p1 < q → M1.Coprime q := fun q hq hlt =>
    (hcop_M43 q hq (by omega)).mul_left ((prime_coprime_of_lt hp1_p hq hlt).pow_left a1)
  have hcop_M2 : ∀ q, q.Prime → p2 < q → M2.Coprime q := fun q hq hlt =>
    (hcop_M1 q hq (by omega)).mul_left ((prime_coprime_of_lt hp2_p hq hlt).pow_left a2)
  let U17 := 14645 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 17 ^ (e17 - 1)
  have hc17 : Covers M17 28 U17 := covers_M17 e5 e13 e17 he5 he13 he17
  have hU17_rel : 16575 * U17 = 14645 * M17 := by
    have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5]
    have hp13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he13]
    have hp17 : 17 * 17 ^ (e17 - 1) = 17 ^ e17 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he17]
    calc 16575 * U17 = 14645 * (3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e13 - 1)) *
            (17 * 17 ^ (e17 - 1))) := by dsimp only [U17]; ring
      _ = 14645 * M17 := by rw [hp5, hp13, hp17]
  have hU17_ge : 14645 ≤ U17 := by
    have h1 : 1 ≤ 5 ^ (e5 - 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    have h2 : 1 ≤ 13 ^ (e13 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    have h3 : 1 ≤ 17 ^ (e17 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    calc 14645 = 14645 * 1 * 1 * 1 := by ring
      _ ≤ 14645 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 17 ^ (e17 - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14645 h1) h2) h3
  -- Lift 43^e43
  let U43 := 44 * 43 ^ (e43 - 1) * U17
  have hc43 : Covers M43 28 U43 :=
    covers_mul_pow e43 (by decide) (by decide) he43
      (hcop_M17 43 hp43_pr (by decide)) hc17 (by clear * - hU17_ge; omega)
  have hU43_rel : 142545 * U43 = 128876 * M43 := by
    have hp43 : 43 * 43 ^ (e43 - 1) = 43 ^ e43 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he43]
    have hmul : 5 * (142545 * U43) = 5 * (128876 * M43) := by
      calc 5 * (142545 * U43)
          = 44 * (43 * 43 ^ (e43 - 1)) * (16575 * U17) := by dsimp only [U43]; ring
        _ = 44 * 43 ^ e43 * (14645 * M17) := by rw [hp43, hU17_rel]
        _ = 5 * (128876 * M43) := by dsimp only [M43]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  have hU43_ge : 644380 ≤ U43 := by
    have h1 : 1 ≤ 43 ^ (e43 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    calc 644380 = 44 * 1 * 14645 := by norm_num
      _ ≤ 44 * 43 ^ (e43 - 1) * U17 := Nat.mul_le_mul (Nat.mul_le_mul_left 44 h1) hU17_ge
  -- Lift p1^a1
  let U1 := (p1 + 1) * p1 ^ (a1 - 1) * U43
  have hc1 : Covers M1 28 U1 :=
    covers_mul_pow a1 (by clear * - hp1_ge; omega) (by decide) ha1
      (hcop_M43 p1 hp1_p (by clear * - hp1_ge; omega)) hc43 (by clear * - hp1_le hU43_ge; omega)
  have hU1_ge_mul : p1 ^ a1 * U43 ≤ U1 := by
    have hpow : p1 * p1 ^ (a1 - 1) = p1 ^ a1 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha1]
    calc p1 ^ a1 * U43 = p1 * p1 ^ (a1 - 1) * U43 := by rw [hpow]
      _ ≤ (p1 + 1) * p1 ^ (a1 - 1) * U43 :=
        Nat.mul_le_mul_right U43 (Nat.mul_le_mul_right _ (Nat.le_succ p1))
  have hU1_rel : 128876 * M1 ≤ 142545 * U1 := by
    calc 128876 * M1 = p1 ^ a1 * (128876 * M43) := by dsimp only [M1]; ring
      _ = p1 ^ a1 * (142545 * U43) := by rw [← hU43_rel]
      _ = 142545 * (p1 ^ a1 * U43) := by ring
      _ ≤ 142545 * U1 := Nat.mul_le_mul_left 142545 hU1_ge_mul
  have hU1_ge : 51550400 ≤ U1 := by
    have h1 : 1 ≤ p1 ^ (a1 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by clear * - hp1_ge; omega))
    calc 51550400 = 80 * 1 * 644380 := by norm_num
      _ ≤ (p1 + 1) * p1 ^ (a1 - 1) * U43 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by clear * - hp1_ge; omega) h1) hU43_ge
  -- Lower bound on M1 and size bound p2 < 26,100
  have hM1_ge : 56305275 ≤ M1 := by
    have h5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5
    have h13 : 13 ≤ 13 ^ e13 := le_pow_of_pos (by decide) he13
    have h17 : 17 ≤ 17 ^ e17 := le_pow_of_pos (by decide) he17
    have h43 : 43 ≤ 43 ^ e43 := le_pow_of_pos (by decide) he43
    have hp1' : 79 ≤ p1 ^ a1 := le_trans hp1_ge (le_pow_of_pos (by clear * - hp1_ge; omega) ha1)
    have h1 : 3 * 5 ^ 2 * 13 * 17 * 43 * 79 ≤ M1 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h13) h17) h43) hp1'
    exact le_trans (by norm_num) h1
  have hp2_lt : p2 < 26100 := by
    by_contra hge
    have hp2_ge26 : 26100 ≤ p2 := by clear * - hge; omega
    have h2 : 26100 ≤ p2 ^ a2 := le_trans hp2_ge26 (le_pow_of_pos (by clear * - hp2_ge26; omega) ha2)
    have h3 : 26100 ≤ p3 ^ a3 := le_trans (by clear * - hp2_ge26 hp3_ge; omega)
      (le_pow_of_pos (by clear * - hp2_ge26 hp3_ge; omega) ha3)
    have h4 : 26100 ≤ p4 ^ a4 := le_trans (by clear * - hp2_ge26 hp3_ge hp4_ge; omega)
      (le_pow_of_pos (by clear * - hp2_ge26 hp3_ge hp4_ge; omega) ha4)
    have hprod : 56305275 * 26100 * 26100 * 26100 ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM1_ge h2) h3) h4
    dsimp only [M1, M43, M17] at hprod
    have hbig : BOUND ≤ 56305275 * 26100 * 26100 * 26100 := by dsimp only [BOUND]; norm_num
    clear * - hprod hbig hn_lt; omega
  -- Lift p2^a2
  let U2 := (p2 + 1) * p2 ^ (a2 - 1) * U1
  have hc2 : Covers M2 28 U2 :=
    covers_mul_pow a2 (by clear * - hp1_ge hp2_ge; omega) (by decide) ha2
      (hcop_M1 p2 hp2_p (by clear * - hp2_ge; omega)) hc1 (by clear * - hp2_lt hU1_ge; omega)
  have hU2_ge_mul : p2 ^ a2 * U1 ≤ U2 := by
    have hpow : p2 * p2 ^ (a2 - 1) = p2 ^ a2 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha2]
    calc p2 ^ a2 * U1 = p2 * p2 ^ (a2 - 1) * U1 := by rw [hpow]
      _ ≤ (p2 + 1) * p2 ^ (a2 - 1) * U1 :=
        Nat.mul_le_mul_right U1 (Nat.mul_le_mul_right _ (Nat.le_succ p2))
  have hU2_rel : 128876 * M2 ≤ 142545 * U2 := by
    calc 128876 * M2 = p2 ^ a2 * (128876 * M1) := by dsimp only [M2]; ring
      _ ≤ p2 ^ a2 * (142545 * U1) := Nat.mul_le_mul_left _ hU1_rel
      _ = 142545 * (p2 ^ a2 * U1) := by ring
      _ ≤ 142545 * U2 := Nat.mul_le_mul_left 142545 hU2_ge_mul
  have hU2_ge : 4227132800 ≤ U2 := by
    have h1 : 1 ≤ p2 ^ (a2 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by clear * - hp1_ge hp2_ge; omega))
    calc 4227132800 = 82 * 1 * 51550400 := by norm_num
      _ ≤ (p2 + 1) * p2 ^ (a2 - 1) * U1 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by clear * - hp1_ge hp2_ge; omega) h1) hU1_ge
  -- Lower bound on M2 and size bound p3 < 469,000
  have hM2_ge : 4560727275 ≤ M2 := by
    have hp2' : 81 ≤ p2 ^ a2 := le_trans (by clear * - hp1_ge hp2_ge; omega)
      (le_pow_of_pos (by clear * - hp1_ge hp2_ge; omega) ha2)
    have h1 : 56305275 * 81 ≤ M2 := Nat.mul_le_mul hM1_ge hp2'
    exact le_trans (by norm_num) h1
  have hp3_lt : p3 < 469000 := by
    by_contra hge
    have hp3_ge469 : 469000 ≤ p3 := by clear * - hge; omega
    have h3 : 469000 ≤ p3 ^ a3 := le_trans hp3_ge469 (le_pow_of_pos (by clear * - hp3_ge469; omega) ha3)
    have h4 : 469000 ≤ p4 ^ a4 := le_trans (by clear * - hp3_ge469 hp4_ge; omega)
      (le_pow_of_pos (by clear * - hp3_ge469 hp4_ge; omega) ha4)
    have hprod : 4560727275 * 469000 * 469000 ≤ M2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul hM2_ge h3) h4
    dsimp only [M2, M1, M43, M17] at hprod
    have hbig : BOUND ≤ 4560727275 * 469000 * 469000 := by dsimp only [BOUND]; norm_num
    clear * - hprod hbig hn_lt; omega
  -- Lift p3^a3
  let U3 := (p3 + 1) * p3 ^ (a3 - 1) * U2
  have hc3 : Covers M3 28 U3 :=
    covers_mul_pow a3 (by clear * - hp1_ge hp2_ge hp3_ge; omega) (by decide) ha3
      (hcop_M2 p3 hp3_p (by clear * - hp3_ge; omega)) hc2 (by clear * - hp3_lt hU2_ge; omega)
  have hU3_ge_mul : p3 ^ a3 * U2 ≤ U3 := by
    have hpow : p3 * p3 ^ (a3 - 1) = p3 ^ a3 := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha3]
    calc p3 ^ a3 * U2 = p3 * p3 ^ (a3 - 1) * U2 := by rw [hpow]
      _ ≤ (p3 + 1) * p3 ^ (a3 - 1) * U2 :=
        Nat.mul_le_mul_right U2 (Nat.mul_le_mul_right _ (Nat.le_succ p3))
  have hU3_rel : 128876 * M3 ≤ 142545 * U3 := by
    calc 128876 * M3 = p3 ^ a3 * (128876 * M2) := by dsimp only [M3]; ring
      _ ≤ p3 ^ a3 * (142545 * U2) := Nat.mul_le_mul_left _ hU2_rel
      _ = 142545 * (p3 ^ a3 * U2) := by ring
      _ ≤ 142545 * U3 := Nat.mul_le_mul_left 142545 hU3_ge_mul
  have hU3_ge : 355079155200 ≤ U3 := by
    have h1 : 1 ≤ p3 ^ (a3 - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by clear * - hp1_ge hp2_ge hp3_ge; omega))
    calc 355079155200 = 84 * 1 * 4227132800 := by norm_num
      _ ≤ (p3 + 1) * p3 ^ (a3 - 1) * U2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by clear * - hp1_ge hp2_ge hp3_ge; omega) h1) hU2_ge
  exact ⟨U3, hc3, hU3_rel, hU3_ge⟩

private lemma close_ge28_from_M3
    {M3 U3 p4 a4 : ℕ}
    (hp4_ge : 85 ≤ p4) (ha4 : 1 ≤ a4)
    (hcop : M3.Coprime p4)
    (hM3_ge : 378540363825 ≤ M3)
    (hc3 : Covers M3 28 U3)
    (hU3_rel : 128876 * M3 ≤ 142545 * U3)
    (hU3_ge : 355079155200 ≤ U3)
    (h5_M3 : 5 ∣ M3) (h4_sM3 : 4 ∣ ∑ d ∈ M3.divisors, d) (hM3_odd : Odd M3)
    (hsn_eq : ∑ d ∈ (M3 * p4 ^ a4).divisors, d = (∑ d ∈ M3.divisors, d) * sigmaPE p4 a4)
    (hsn_lt : 2 * ∑ d ∈ (M3 * p4 ^ a4).divisors, d < 5 * (M3 * p4 ^ a4))
    (hn_lt : M3 * p4 ^ a4 < BOUND)
    (hweird : (M3 * p4 ^ a4).Weird)
    (hdef : ∀ d ∈ (M3 * p4 ^ a4).properDivisors, d.Deficient)
    (hΔ_ge28 : 28 ≤ (∑ d ∈ (M3 * p4 ^ a4).divisors, d) - 2 * (M3 * p4 ^ a4)) : False := by
  set n := M3 * p4 ^ a4 with hn_def
  set sM3 := ∑ d ∈ M3.divisors, d with hsM3_def
  set sn := ∑ d ∈ n.divisors, d with hsn_def
  set Δ := sn - 2 * n with hΔ_def
  have hM3_pos : 0 < M3 := by clear * - hM3_ge; omega
  have hp4_pow_gt1 : 1 < p4 ^ a4 :=
    lt_of_lt_of_le (by clear * - hp4_ge; omega) (le_pow_of_pos (by clear * - hp4_ge; omega) ha4)
  have hM3_lt_n : M3 < n := lt_mul_of_one_lt_right hM3_pos hp4_pow_gt1
  have hn_pos : 0 < n := lt_trans hM3_pos hM3_lt_n
  have hab : 2 * n < sn := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    have hdiv : sn = n + ∑ d ∈ n.properDivisors, d := by
      rw [hsn_def, ← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
    clear * - h1 hdiv; omega
  have hM3_def : sM3 < 2 * M3 :=
    deficient_mul_lt (dvd_mul_right M3 (p4 ^ a4)) hM3_lt_n hdef
  have hD3_ge : 2 ≤ 2 * M3 - sM3 := by
    rcases h4_sM3 with ⟨k, hk⟩
    rcases hM3_odd with ⟨r, hr⟩
    clear * - hM3_def hk hr; omega
  have hclose : ∀ T : Finset ℕ, T ⊆ n.properDivisors → ∑ d ∈ T, d = Δ → False :=
    fun T hT_sub hT_sum => hweird.2 (pseudoperfect_of_excess_sum hn_pos hab T hT_sub hT_sum)
  by_cases hstep4 : (p4 + 1) * 28 + p4 ≤ U3 + 2
  · let Un := (p4 + 1) * p4 ^ (a4 - 1) * U3
    have hcn : Covers n 28 Un :=
      covers_mul_pow a4 (by clear * - hp4_ge; omega) (by decide) ha4 hcop hc3 hstep4
    have hUn_ge_mul : p4 ^ a4 * U3 ≤ Un := by
      have hpow : p4 * p4 ^ (a4 - 1) = p4 ^ a4 := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha4]
      calc p4 ^ a4 * U3 = p4 * p4 ^ (a4 - 1) * U3 := by rw [hpow]
        _ ≤ (p4 + 1) * p4 ^ (a4 - 1) * U3 :=
          Nat.mul_le_mul_right U3 (Nat.mul_le_mul_right _ (Nat.le_succ p4))
    have hUn_rel : 128876 * n ≤ 142545 * Un := by
      calc 128876 * n = p4 ^ a4 * (128876 * M3) := by rw [hn_def]; ring
        _ ≤ p4 ^ a4 * (142545 * U3) := Nat.mul_le_mul_left _ hU3_rel
        _ = 142545 * (p4 ^ a4 * U3) := by ring
        _ ≤ 142545 * Un := Nat.mul_le_mul_left 142545 hUn_ge_mul
    have hΔ_le_Un : Δ ≤ Un := by clear * - hΔ_def hsn_lt hUn_rel; omega
    obtain ⟨T, hT_sub, hT_sum⟩ := hcn Δ hΔ_ge28 hΔ_le_Un
    exact hclose T hT_sub hT_sum
  · have ha4_eq1 : a4 = 1 := by
      by_contra hne
      have ha4_ge2 : 2 ≤ a4 := by clear * - ha4 hne; omega
      have hp4_ge52 : 52000 ≤ p4 := by clear * - hstep4 hU3_ge; omega
      have hpow2 : 52000 ^ 2 ≤ p4 ^ a4 := by
        calc 52000 ^ 2 ≤ p4 ^ 2 := Nat.pow_le_pow_left hp4_ge52 2
          _ ≤ p4 ^ a4 := Nat.pow_le_pow_right (by clear * - hp4_ge; omega) ha4_ge2
      have hprod : 378540363825 * 52000 ^ 2 ≤ n := by
        rw [hn_def]; exact Nat.mul_le_mul hM3_ge hpow2
      have hbig : BOUND ≤ 378540363825 * 52000 ^ 2 := by dsimp only [BOUND]; norm_num
      clear * - hprod hbig hn_lt; omega
    have hn_eq : n = M3 * p4 := by rw [hn_def, ha4_eq1, pow_one]
    have hsn_eq1 : sn = sM3 * (p4 + 1) := by
      rw [hsn_eq, ha4_eq1]; simp [sigmaPE, add_comm]
    have hM3_sub_n : M3.properDivisors ⊆ n.properDivisors := by
      rw [hn_eq]; exact properDivisors_subset_mul (by clear * - hp4_ge; omega)
    have hΔ_ub : Δ + 2 * p4 < 2 * M3 := by
      have h1 : Δ + 2 * M3 * p4 = sM3 * (p4 + 1) := by
        have : 2 * n = 2 * M3 * p4 := by rw [hn_eq]; ring
        clear * - hΔ_def hsn_eq1 hab this; omega
      have h2 : sM3 * p4 + (2 * M3 - sM3) * p4 = 2 * M3 * p4 := by
        rw [← add_mul, Nat.add_sub_of_le (le_of_lt hM3_def)]
      have h3 : 2 * p4 ≤ (2 * M3 - sM3) * p4 := Nat.mul_le_mul_right p4 hD3_ge
      have h4 : sM3 * (p4 + 1) = sM3 * p4 + sM3 := by ring
      clear * - h1 h2 h3 h4 hM3_def; omega
    have hM3_mem_n : M3 ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨dvd_mul_right M3 (p4 ^ a4), hM3_lt_n⟩
    have h5p4_mem_n : 5 * p4 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [hn_eq]; exact Nat.mul_dvd_mul_right h5_M3 p4
      · rw [hn_eq]
        exact Nat.mul_lt_mul_of_pos_right (by clear * - hM3_ge; omega) (by clear * - hp4_ge; omega)
    by_cases hΔ_le_U3 : Δ ≤ U3
    · obtain ⟨T, hT_sub, hT_sum⟩ := hc3 Δ hΔ_ge28 hΔ_le_U3
      exact hclose T (Finset.Subset.trans hT_sub hM3_sub_n) hT_sum
    by_cases hΔ_ge_M3 : M3 + 28 ≤ Δ
    · by_cases hΔ_le_MU : Δ ≤ M3 + U3
      · obtain ⟨T, hT_sub, hT_sum⟩ := hc3 (Δ - M3) (by clear * - hΔ_ge_M3; omega) (by clear * - hΔ_le_MU; omega)
        have hM3_nmem : M3 ∉ T := fun hmem =>
          (lt_irrefl M3) (Nat.mem_properDivisors.mp (hT_sub hmem)).2
        refine hclose (insert M3 T) ?_ ?_
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact hM3_mem_n
          · exact hM3_sub_n (hT_sub hxT)
        · rw [Finset.sum_insert hM3_nmem, hT_sum]; clear * - hΔ_ge_M3; omega
      · -- M3 + U3 < Δ: subtract M3 + 5 * p4
        have ht_lo : 28 ≤ Δ - M3 - 5 * p4 := by clear * - hΔ_le_MU hΔ_ub hU3_rel hM3_ge; omega
        have ht_hi : Δ - M3 - 5 * p4 ≤ U3 := by clear * - hΔ_ub hstep4 hU3_rel hM3_ge; omega
        obtain ⟨T, hT_sub, hT_sum⟩ := hc3 (Δ - M3 - 5 * p4) ht_lo ht_hi
        have h5p4_nmem : 5 * p4 ∉ T := fun hmem =>
          coprime_not_dvd_of_dvd (by clear * - hp4_ge; omega) hcop
            (Nat.mem_properDivisors.mp (hT_sub hmem)).1 (dvd_mul_left p4 5)
        have hM3_ne_5p4 : M3 ≠ 5 * p4 := fun heq =>
          coprime_not_dvd_of_dvd (by clear * - hp4_ge; omega) hcop (dvd_refl M3)
            (by rw [heq]; exact dvd_mul_left p4 5)
        have hM3_nmem : M3 ∉ insert (5 * p4) T := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hxT
          · exact hM3_ne_5p4 heq
          · exact (lt_irrefl M3) (Nat.mem_properDivisors.mp (hT_sub hxT)).2
        refine hclose (insert M3 (insert (5 * p4) T)) ?_ ?_
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hM3_mem_n
          · rcases Finset.mem_insert.mp hx1 with rfl | hxT
            · exact h5p4_mem_n
            · exact hM3_sub_n (hT_sub hxT)
        · rw [Finset.sum_insert hM3_nmem, Finset.sum_insert h5p4_nmem, hT_sum]
          clear * - hΔ_le_MU hΔ_ub hU3_rel hM3_ge; omega
    by_cases h6p4 : M3 ≤ 6 * p4
    · have ht_lo : 28 ≤ Δ - p4 := by clear * - hΔ_le_U3 hΔ_ub hU3_rel hM3_ge; omega
      have ht_hi : Δ - p4 ≤ U3 := by clear * - hΔ_ge_M3 h6p4 hU3_rel hM3_ge; omega
      obtain ⟨T, hT_sub, hT_sum⟩ := hc3 (Δ - p4) ht_lo ht_hi
      have hp4_nmem : p4 ∉ T := fun hmem =>
        coprime_not_dvd_of_dvd (by clear * - hp4_ge; omega) hcop
          (Nat.mem_properDivisors.mp (hT_sub hmem)).1 (dvd_refl p4)
      have hp4_mem_n : p4 ∈ n.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨by rw [hn_eq]; exact dvd_mul_left p4 M3, by
          rw [hn_eq]; exact lt_mul_of_one_lt_left (by clear * - hp4_ge; omega)
            (by clear * - hM3_ge; omega)⟩
      refine hclose (insert p4 T) ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hp4_mem_n
        · exact hM3_sub_n (hT_sub hxT)
      · rw [Finset.sum_insert hp4_nmem, hT_sum]; clear * - ht_lo; omega
    · have ht_lo : 28 ≤ Δ - 5 * p4 := by clear * - hΔ_le_U3 h6p4 hU3_rel hM3_ge; omega
      have ht_hi : Δ - 5 * p4 ≤ U3 := by clear * - hΔ_ge_M3 hstep4 hU3_rel hM3_ge; omega
      obtain ⟨T, hT_sub, hT_sum⟩ := hc3 (Δ - 5 * p4) ht_lo ht_hi
      have h5p4_nmem : 5 * p4 ∉ T := fun hmem =>
        coprime_not_dvd_of_dvd (by clear * - hp4_ge; omega) hcop
          (Nat.mem_properDivisors.mp (hT_sub hmem)).1 (dvd_mul_left p4 5)
      refine hclose (insert (5 * p4) T) ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact h5p4_mem_n
        · exact hM3_sub_n (hT_sub hxT)
      · rw [Finset.sum_insert h5p4_nmem, hT_sum]; clear * - ht_lo; omega

/- ### Part 5: Sharded `Δ ∈ {2, 10}` dispatch and main box closure -/

private lemma close_delta_e5
    {e5 e13 e17 e43 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he5 : 2 ≤ e5) (he5_le : e5 ≤ 12) (he13 : 1 ≤ e13) (he17 : 1 ≤ e17) (he43 : 1 ≤ e43)
    (hp1_p : p1.Prime) (hp1_odd : Odd p1) (hp1_ge : 79 ≤ p1) (hp1_le : p1 ≤ 218) (ha1 : 1 ≤ a1)
    (hp2_ge : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2) (hp3_ge : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4_ge : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_lt : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < BOUND)
    (hbad_s5 : badDiv (4 * sigmaPE 5 e5) = false)
    (hbad_s13 : badDiv (4 * sigmaPE 5 e5 * sigmaPE 13 e13) = false)
    (hbad_s17 : badDiv (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17) = false)
    (hbad_s43 : badDiv (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43) = false)
    (hM13_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 < 2 * (3 * 5 ^ e5 * 13 ^ e13))
    (hM17_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17))
    (hM43_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43))
    (hab : 2 * (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    walkPow p1 ((p1 + 2) * (p1 + 4) * (p1 + 6)) (fun M1' s1' => checkM1 p1 M1' s1')
      (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43)
      (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43) 6 p1 (1 + p1) = true := by
  have hchk := checkE5_ok he5 he5_le
  have h17_le : 17 ≤ 17 ^ e17 := le_pow_of_pos (by decide) he17
  have h43_le : 43 ≤ 43 ^ e43 := le_pow_of_pos (by decide) he43
  have hp1' : 79 ≤ p1 ^ a1 := le_trans hp1_ge (le_pow_of_pos (by clear * - hp1_ge; omega) ha1)
  have hp2' : 81 ≤ p2 ^ a2 := le_trans (by clear * - hp1_ge hp2_ge; omega)
    (le_pow_of_pos (by clear * - hp1_ge hp2_ge; omega) ha2)
  have hp3' : 83 ≤ p3 ^ a3 := le_trans (by clear * - hp1_ge hp2_ge hp3_ge; omega)
    (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge; omega) ha3)
  have hp4' : 85 ≤ p4 ^ a4 := le_trans (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega)
    (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega) ha4)
  unfold checkE5 at hchk
  rw [if_neg (by rw [hbad_s5]; decide)] at hchk
  have hlt13 : 3 * 5 ^ e5 * 13 ^ e13 * (17 * 43 * 79 * 81 * 83 * 85) < BOUND := by
    have hle : 3 * 5 ^ e5 * 13 ^ e13 * (17 * 43 * 79 * 81 * 83 * 85) ≤
        3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have : 3 * 5 ^ e5 * 13 ^ e13 * (17 * 43 * 79 * 81 * 83 * 85) =
          3 * 5 ^ e5 * 13 ^ e13 * 17 * 43 * 79 * 81 * 83 * 85 := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h17_le) h43_le) hp1') hp2') hp3') hp4'
    exact lt_of_le_of_lt hle hn_lt
  have h17w := walkPow_sound 13 (17 * 43 * 79 * 81 * 83 * 85) _ _ _ (by decide) 8 1 e13 hchk he13 hlt13 hM13_def
  rw [if_neg (by rw [hbad_s13]; decide)] at h17w
  have hlt17 : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * (43 * 79 * 81 * 83 * 85) < BOUND := by
    have hle : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * (43 * 79 * 81 * 83 * 85) ≤
        3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * (43 * 79 * 81 * 83 * 85) =
          3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 * 79 * 81 * 83 * 85 := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ h43_le) hp1') hp2') hp3') hp4'
    exact lt_of_le_of_lt hle hn_lt
  have h43w := walkPow_sound 17 (43 * 79 * 81 * 83 * 85) _ _ _ (by decide) 8 1 e17 h17w he17 hlt17 hM17_def
  rw [if_neg (by rw [hbad_s17]; decide)] at h43w
  have hlt43 : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * (79 * 81 * 83 * 85) < BOUND := by
    have hle : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * (79 * 81 * 83 * 85) ≤
        3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * (79 * 81 * 83 * 85) =
          3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * 79 * 81 * 83 * 85 := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1') hp2') hp3') hp4'
    exact lt_of_le_of_lt hle hn_lt
  have h43chk := walkPow_sound 43 (79 * 81 * 83 * 85) checkM43 _ _ (by decide) 6 1 e43 h43w he43 hlt43 hM43_def
  unfold checkM43 at h43chk
  rw [if_neg (by rw [hbad_s43]; decide)] at h43chk
  have hp1_mem : p1 ∈ p1List := by
    rcases hp1_odd with ⟨k, hk⟩
    exact checkOddPrimes_sound p1List 70 79 p1 p1List_ok hp1_ge
      (by clear * - hp1_le; omega) (by clear * - hp1_ge hk; omega)
      (hasSmallDiv_false_of_prime hp1_p (by clear * - hp1_ge; omega))
  have hbranch := List.all_eq_true.mp h43chk p1 hp1_mem
  have hguard : ¬ (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43 *
      p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43) * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5)) := by
    set M43 := 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43
    set s43 := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43
    have h1 : (p1 - 1) * sigmaPE p1 a1 < p1 * p1 ^ a1 :=
      sigmaPE_lt_mul p1 a1 (by clear * - hp1_ge; omega)
    have h2 : (p1 + 1) * sigmaPE p2 a2 < (p1 + 2) * p2 ^ a2 :=
      sigmaPE_le_ratio (q := p1 + 2) (by clear * - hp1_ge; omega) hp2_ge
    have h3 : (p1 + 3) * sigmaPE p3 a3 < (p1 + 4) * p3 ^ a3 :=
      sigmaPE_le_ratio (q := p1 + 4) (by clear * - hp1_ge; omega) (by clear * - hp2_ge hp3_ge; omega)
    have h4 : (p1 + 5) * sigmaPE p4 a4 < (p1 + 6) * p4 ^ a4 :=
      sigmaPE_le_ratio (q := p1 + 6) (by clear * - hp1_ge; omega) (by clear * - hp2_ge hp3_ge hp4_ge; omega)
    have hm12 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have hm123 := Nat.mul_lt_mul_of_lt_of_lt hm12 h3
    have hm1234 := Nat.mul_lt_mul_of_lt_of_lt hm123 h4
    have hs43_pos : 0 < s43 := by
      have ha := sigmaPE_pos 5 e5
      have hb := sigmaPE_pos 13 e13
      have hc := sigmaPE_pos 17 e17
      have hd := sigmaPE_pos 43 e43
      dsimp only [s43]; positivity
    have hmul_rhs := Nat.mul_lt_mul_of_pos_left hm1234 hs43_pos
    have hpos_p : 0 < (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) := by
      have a : 0 < p1 - 1 := by clear * - hp1_ge; omega
      have b : 0 < p1 + 1 := by omega
      have c : 0 < p1 + 3 := by omega
      have d : 0 < p1 + 5 := by omega
      positivity
    have hmul_lhs := Nat.mul_lt_mul_of_pos_left hab hpos_p
    have hcomb : (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (2 * M43 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5)) <
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (s43 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) := by
      calc (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
            (2 * M43 * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5))
          = (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) *
            (2 * (M43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
        _ < (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) *
            (s43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := hmul_lhs
        _ = s43 * (((p1 - 1) * sigmaPE p1 a1) * ((p1 + 1) * sigmaPE p2 a2) *
            ((p1 + 3) * sigmaPE p3 a3) * ((p1 + 5) * sigmaPE p4 a4)) := by ring
        _ < s43 * ((p1 * p1 ^ a1) * ((p1 + 2) * p2 ^ a2) * ((p1 + 4) * p3 ^ a3) *
            ((p1 + 6) * p4 ^ a4)) := hmul_rhs
        _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
            (s43 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) := by ring
    have hstrict := Nat.lt_of_mul_lt_mul_left hcomb
    clear * - hstrict; omega
  rw [if_neg hguard] at hbranch
  exact hbranch

private lemma lt_sum_divisors_of_gt_one {m : ℕ} (hm : 1 < m) :
    m < ∑ d ∈ m.divisors, d := by
  have hm_pos : 0 < m := by omega
  have h1_mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
  have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, hm_pos.ne'⟩
  have hne : (1 : ℕ) ≠ m := by omega
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h1_mem
    · rw [Finset.mem_singleton.mp hx']; exact hm_mem
  have hsum : 1 + m ≤ ∑ d ∈ m.divisors, d := by
    have := Finset.sum_le_sum_of_subset (f := id) hsub
    rw [Finset.sum_pair hne] at this
    simpa using this
  omega

private lemma close_box
    {e5 e13 e17 e43 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he17 : 1 ≤ e17) (he43 : 1 ≤ e43)
    (hp1_p : p1.Prime) (hp1_odd : Odd p1) (hp1_ge : 79 ≤ p1) (ha1 : 1 ≤ a1)
    (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp2_ge : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3_p : p3.Prime) (hp3_odd : Odd p3) (hp3_ge : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4_p : p4.Prime) (hp4_odd : Odd p4) (hp4_ge : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_lt : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < BOUND)
    (hweird : (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Weird)
    (hdef : ∀ d ∈ (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors,
      d.Deficient) : False := by
  let M5 := 3 * 5 ^ e5
  let M13 := M5 * 13 ^ e13
  let M17 := M13 * 17 ^ e17
  let M43 := M17 * 43 ^ e43
  let M1 := M43 * p1 ^ a1
  let M2 := M1 * p2 ^ a2
  let M3 := M2 * p3 ^ a3
  let n := M3 * p4 ^ a4
  have hp3_pr : (3 : ℕ).Prime := by decide
  have hp5_pr : (5 : ℕ).Prime := by decide
  have hp13_pr : (13 : ℕ).Prime := by decide
  have hp17_pr : (17 : ℕ).Prime := by decide
  have hp43_pr : (43 : ℕ).Prime := by decide
  have hcop_M5 : ∀ q, q.Prime → 5 < q → M5.Coprime q := fun q hq hlt =>
    (prime_coprime_of_lt hp3_pr hq (by omega)).mul_left ((prime_coprime_of_lt hp5_pr hq hlt).pow_left e5)
  have hcop_M13 : ∀ q, q.Prime → 13 < q → M13.Coprime q := fun q hq hlt =>
    (hcop_M5 q hq (by omega)).mul_left ((prime_coprime_of_lt hp13_pr hq hlt).pow_left e13)
  have hcop_M17 : ∀ q, q.Prime → 17 < q → M17.Coprime q := fun q hq hlt =>
    (hcop_M13 q hq (by omega)).mul_left ((prime_coprime_of_lt hp17_pr hq hlt).pow_left e17)
  have hcop_M43 : ∀ q, q.Prime → 43 < q → M43.Coprime q := fun q hq hlt =>
    (hcop_M17 q hq (by omega)).mul_left ((prime_coprime_of_lt hp43_pr hq hlt).pow_left e43)
  have hcop_M1 : ∀ q, q.Prime → p1 < q → M1.Coprime q := fun q hq hlt =>
    (hcop_M43 q hq (by omega)).mul_left ((prime_coprime_of_lt hp1_p hq hlt).pow_left a1)
  have hcop_M2 : ∀ q, q.Prime → p2 < q → M2.Coprime q := fun q hq hlt =>
    (hcop_M1 q hq (by omega)).mul_left ((prime_coprime_of_lt hp2_p hq hlt).pow_left a2)
  have hcop_M3 : ∀ q, q.Prime → p3 < q → M3.Coprime q := fun q hq hlt =>
    (hcop_M2 q hq (by omega)).mul_left ((prime_coprime_of_lt hp3_p hq hlt).pow_left a3)
  have hsM5 : ∑ d ∈ M5.divisors, d = 4 * sigmaPE 5 e5 := by
    dsimp only [M5]
    rw [sum_divisors_mul_coprime ((prime_coprime_of_lt hp3_pr hp5_pr (by decide)).pow_right e5),
      show ∑ d ∈ (3 : ℕ).divisors, d = 4 by decide, sum_divisors_prime_pow hp5_pr e5]
  have hsM13 : ∑ d ∈ M13.divisors, d = (∑ d ∈ M5.divisors, d) * sigmaPE 13 e13 := by
    dsimp only [M13]
    rw [sum_divisors_mul_coprime ((hcop_M5 13 hp13_pr (by decide)).pow_right e13),
      sum_divisors_prime_pow hp13_pr e13]
  have hsM17 : ∑ d ∈ M17.divisors, d = (∑ d ∈ M13.divisors, d) * sigmaPE 17 e17 := by
    dsimp only [M17]
    rw [sum_divisors_mul_coprime ((hcop_M13 17 hp17_pr (by decide)).pow_right e17),
      sum_divisors_prime_pow hp17_pr e17]
  have hsM43 : ∑ d ∈ M43.divisors, d = (∑ d ∈ M17.divisors, d) * sigmaPE 43 e43 := by
    dsimp only [M43]
    rw [sum_divisors_mul_coprime ((hcop_M17 43 hp43_pr (by decide)).pow_right e43),
      sum_divisors_prime_pow hp43_pr e43]
  have hsM1 : ∑ d ∈ M1.divisors, d = (∑ d ∈ M43.divisors, d) * sigmaPE p1 a1 := by
    dsimp only [M1]
    rw [sum_divisors_mul_coprime ((hcop_M43 p1 hp1_p (by clear * - hp1_ge; omega)).pow_right a1),
      sum_divisors_prime_pow hp1_p a1]
  have hsM2 : ∑ d ∈ M2.divisors, d = (∑ d ∈ M1.divisors, d) * sigmaPE p2 a2 := by
    dsimp only [M2]
    rw [sum_divisors_mul_coprime ((hcop_M1 p2 hp2_p (by clear * - hp2_ge; omega)).pow_right a2),
      sum_divisors_prime_pow hp2_p a2]
  have hsM3 : ∑ d ∈ M3.divisors, d = (∑ d ∈ M2.divisors, d) * sigmaPE p3 a3 := by
    dsimp only [M3]
    rw [sum_divisors_mul_coprime ((hcop_M2 p3 hp3_p (by clear * - hp3_ge; omega)).pow_right a3),
      sum_divisors_prime_pow hp3_p a3]
  have hsn : ∑ d ∈ n.divisors, d = (∑ d ∈ M3.divisors, d) * sigmaPE p4 a4 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime ((hcop_M3 p4 hp4_p (by clear * - hp4_ge; omega)).pow_right a4),
      sum_divisors_prime_pow hp4_p a4]
  have hratio_M43 : 24192 * ∑ d ∈ M43.divisors, d < 47515 * M43 := by
    have h5 : 4 * sigmaPE 5 e5 < 5 * 5 ^ e5 := sigmaPE_lt_mul 5 e5 (by decide)
    have h13 : 12 * sigmaPE 13 e13 < 13 * 13 ^ e13 := sigmaPE_lt_mul 13 e13 (by decide)
    have h17 : 16 * sigmaPE 17 e17 < 17 * 17 ^ e17 := sigmaPE_lt_mul 17 e17 (by decide)
    have h43 : 42 * sigmaPE 43 e43 < 43 * 43 ^ e43 := sigmaPE_lt_mul 43 e43 (by decide)
    have hm1 := Nat.mul_lt_mul_of_lt_of_lt h5 h13
    have hm2 := Nat.mul_lt_mul_of_lt_of_lt hm1 h17
    have hm3 := Nat.mul_lt_mul_of_lt_of_lt hm2 h43
    have hmul : 4 * (24192 * ∑ d ∈ M43.divisors, d) < 4 * (47515 * M43) := by
      calc 4 * (24192 * ∑ d ∈ M43.divisors, d)
          = 3 * (4 * ((((4 * sigmaPE 5 e5) * (12 * sigmaPE 13 e13)) *
              (16 * sigmaPE 17 e17)) * (42 * sigmaPE 43 e43))) := by
            rw [hsM43, hsM17, hsM13, hsM5]; ring
        _ < 3 * (4 * ((((5 * 5 ^ e5) * (13 * 13 ^ e13)) *
              (17 * 17 ^ e17)) * (43 * 43 ^ e43))) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hm3 (by decide)) (by decide)
        _ = 4 * (47515 * M43) := by dsimp only [M43, M17, M13, M5]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hn_pos : 0 < n := by
    have h1 : 0 < 5 ^ e5 := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    have h2 : 0 < 13 ^ e13 := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    have h3 : 0 < 17 ^ e17 := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    have h4 : 0 < 43 ^ e43 := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    have h5 : 0 < p1 ^ a1 := Nat.pos_of_ne_zero (pow_ne_zero _ (by clear * - hp1_ge; omega))
    have h6 : 0 < p2 ^ a2 := Nat.pos_of_ne_zero (pow_ne_zero _ (by clear * - hp1_ge hp2_ge; omega))
    have h7 : 0 < p3 ^ a3 := Nat.pos_of_ne_zero (pow_ne_zero _ (by clear * - hp1_ge hp2_ge hp3_ge; omega))
    have h8 : 0 < p4 ^ a4 := Nat.pos_of_ne_zero (pow_ne_zero _ (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega))
    dsimp only [n, M3, M2, M1, M43, M17, M13, M5]
    positivity
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    have hdiv : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
      rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
    clear * - h1 hdiv; omega
  obtain ⟨hp1_le, hsn_lt⟩ := ratio_bounds hp1_ge hp2_ge hp3_ge hp4_ge rfl
    (by rw [hsn, hsM3, hsM2, hsM1]) hratio_M43 hab
  have hM3_ge : 378540363825 ≤ M3 := by
    have h5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5
    have h13 : 13 ≤ 13 ^ e13 := le_pow_of_pos (by decide) he13
    have h17 : 17 ≤ 17 ^ e17 := le_pow_of_pos (by decide) he17
    have h43 : 43 ≤ 43 ^ e43 := le_pow_of_pos (by decide) he43
    have hp1' : 79 ≤ p1 ^ a1 := le_trans hp1_ge (le_pow_of_pos (by clear * - hp1_ge; omega) ha1)
    have hp2' : 81 ≤ p2 ^ a2 := le_trans (by clear * - hp1_ge hp2_ge; omega)
      (le_pow_of_pos (by clear * - hp1_ge hp2_ge; omega) ha2)
    have hp3' : 83 ≤ p3 ^ a3 := le_trans (by clear * - hp1_ge hp2_ge hp3_ge; omega)
      (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge; omega) ha3)
    have h1 : 3 * 5 ^ 2 * 13 * 17 * 43 * 79 * 81 * 83 ≤ M3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h13) h17) h43) hp1') hp2') hp3'
    exact le_trans (by norm_num) h1
  have h5_M3 : 5 ∣ M3 := by
    rcases dvd_pow_self 5 (by clear * - he5; omega : e5 ≠ 0) with ⟨c, hc⟩
    exact ⟨3 * c * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by
      dsimp only [M3, M2, M1, M43, M17, M13, M5]; rw [hc]; ring⟩
  have h4_sM3 : 4 ∣ ∑ d ∈ M3.divisors, d := by
    rw [hsM3, hsM2, hsM1, hsM43, hsM17, hsM13, hsM5]
    exact ⟨sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hM3_odd : Odd M3 :=
    ((((((((by decide : Odd 3).mul ((by decide : Odd 5).pow)).mul
      ((by decide : Odd 13).pow)).mul ((by decide : Odd 17).pow)).mul
      ((by decide : Odd 43).pow)).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow)
  -- Case Δ ≥ 28: close purely symbolically
  by_cases hΔ28 : 28 ≤ (∑ d ∈ n.divisors, d) - 2 * n
  · obtain ⟨U3, hc3, hU3_rel, hU3_ge⟩ :=
      lift_to_M3 he5 he13 he17 he43 hp1_p hp1_ge hp1_le ha1 hp2_p hp2_ge ha2
        hp3_p hp3_ge ha3 hp4_ge ha4 hn_lt
    exact close_ge28_from_M3 (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega) ha4
      (hcop_M3 p4 hp4_p (by clear * - hp4_ge; omega))
      hM3_ge hc3 hU3_rel hU3_ge h5_M3 h4_sM3 hM3_odd
      hsn hsn_lt hn_lt hweird hdef hΔ28
  -- Case Δ < 28: Δ ≡ 2 (mod 4) ⇒ Δ ∈ {2, 6, 10, 14, 18, 22, 26}
  have hΔ_mod : ((∑ d ∈ n.divisors, d) - 2 * n) % 4 = 2 := by
    have h4_sn : 4 ∣ ∑ d ∈ n.divisors, d := by rw [hsn]; exact dvd_mul_of_dvd_left h4_sM3 _
    have hn_odd : Odd n := hM3_odd.mul hp4_odd.pow
    rcases h4_sn with ⟨k, hk⟩
    rcases hn_odd with ⟨r, hr⟩
    clear * - hab hk hr; omega
  have hM3_lt_n : M3 < n :=
    lt_mul_of_one_lt_right (by clear * - hM3_ge; omega)
      (lt_of_lt_of_le (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega)
        (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega) ha4))
  have hclose : ∀ T : Finset ℕ, T ⊆ n.properDivisors → ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n → False :=
    fun T hT_sub hT_sum => hweird.2 (pseudoperfect_of_excess_sum hn_pos hab T hT_sub hT_sum)
  have h3_n : 3 ∣ n :=
    ⟨5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by
      dsimp only [n, M3, M2, M1, M43, M17, M13, M5]; ring⟩
  have h5_n : 5 ∣ n := dvd_mul_of_dvd_left h5_M3 _
  have h25_n : 25 ∣ n := by
    have h25_pow : 5 ^ 2 ∣ 5 ^ e5 := pow_dvd_pow 5 he5
    rcases h25_pow with ⟨c, hc⟩
    exact ⟨3 * c * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by
      dsimp only [n, M3, M2, M1, M43, M17, M13, M5]; rw [hc]; ring⟩
  have h13_n : 13 ∣ n := by
    rcases dvd_pow_self 13 (by clear * - he13; omega : e13 ≠ 0) with ⟨c, hc⟩
    exact ⟨3 * 5 ^ e5 * c * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by
      dsimp only [n, M3, M2, M1, M43, M17, M13, M5]; rw [hc]; ring⟩
  have h17_n : 17 ∣ n := by
    rcases dvd_pow_self 17 (by clear * - he17; omega : e17 ≠ 0) with ⟨c, hc⟩
    exact ⟨3 * 5 ^ e5 * 13 ^ e13 * c * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by
      dsimp only [n, M3, M2, M1, M43, M17, M13, M5]; rw [hc]; ring⟩
  have h43_n : 43 ∣ n := by
    rcases dvd_pow_self 43 (by clear * - he43; omega : e43 ≠ 0) with ⟨c, hc⟩
    exact ⟨3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by
      dsimp only [n, M3, M2, M1, M43, M17, M13, M5]; rw [hc]; ring⟩
  have hΔ_cases : (∑ d ∈ n.divisors, d) - 2 * n = 6 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 14 ∨
      (∑ d ∈ n.divisors, d) - 2 * n = 18 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 22 ∨
      (∑ d ∈ n.divisors, d) - 2 * n = 26 ∨
      ((∑ d ∈ n.divisors, d) - 2 * n = 2 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 10) := by
    clear * - hΔ28 hΔ_mod; omega
  rcases hΔ_cases with h6 | h14 | h18 | h22 | h26 | h2_10
  · refine hclose ({1, 5} : Finset ℕ) ?_ (by rw [h6]; decide)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by clear * - hM3_ge hM3_lt_n; omega⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Nat.mem_properDivisors.mpr ⟨h5_n, by clear * - hM3_ge hM3_lt_n; omega⟩
  · refine hclose ({1, 13} : Finset ℕ) ?_ (by rw [h14]; decide)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by clear * - hM3_ge hM3_lt_n; omega⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Nat.mem_properDivisors.mpr ⟨h13_n, by clear * - hM3_ge hM3_lt_n; omega⟩
  · refine hclose ({5, 13} : Finset ℕ) ?_ (by rw [h18]; decide)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.mem_properDivisors.mpr ⟨h5_n, by clear * - hM3_ge hM3_lt_n; omega⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Nat.mem_properDivisors.mpr ⟨h13_n, by clear * - hM3_ge hM3_lt_n; omega⟩
  · refine hclose ({1, 3, 5, 13} : Finset ℕ) ?_ (by rw [h22]; decide)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by clear * - hM3_ge hM3_lt_n; omega⟩
    rcases Finset.mem_insert.mp hx1 with rfl | hx2
    · exact Nat.mem_properDivisors.mpr ⟨h3_n, by clear * - hM3_ge hM3_lt_n; omega⟩
    rcases Finset.mem_insert.mp hx2 with rfl | hx3
    · exact Nat.mem_properDivisors.mpr ⟨h5_n, by clear * - hM3_ge hM3_lt_n; omega⟩
    · rw [Finset.mem_singleton.mp hx3]
      exact Nat.mem_properDivisors.mpr ⟨h13_n, by clear * - hM3_ge hM3_lt_n; omega⟩
  · refine hclose ({1, 25} : Finset ℕ) ?_ (by rw [h26]; decide)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by clear * - hM3_ge hM3_lt_n; omega⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Nat.mem_properDivisors.mpr ⟨h25_n, by clear * - hM3_ge hM3_lt_n; omega⟩
  · -- Remaining case: Δ = 2 or Δ = 10
    have hnot_dvd_sn : ∀ q, q ∣ n → ¬ q ∣ 2 → ¬ q ∣ 10 → ¬ q ∣ ∑ d ∈ n.divisors, d := by
      intro q hqn hq2 hq10 hqsn
      rcases hqn with ⟨b, hb⟩
      rcases hqsn with ⟨a, ha⟩
      rcases h2_10 with h2 | h10
      · have hsn2 : ∑ d ∈ n.divisors, d = 2 * n + 2 := by clear * - hab h2; omega
        have hsub : q * (a - 2 * b) = 2 := by
          rw [Nat.mul_sub_left_distrib]
          have h2n : 2 * n = q * (2 * b) := by rw [hb]; ring
          clear * - hsn2 ha h2n; omega
        exact hq2 ⟨a - 2 * b, hsub.symm⟩
      · have hsn10 : ∑ d ∈ n.divisors, d = 2 * n + 10 := by clear * - hab h10; omega
        have hsub : q * (a - 2 * b) = 10 := by
          rw [Nat.mul_sub_left_distrib]
          have h2n : 2 * n = q * (2 * b) := by rw [hb]; ring
          clear * - hsn10 ha h2n; omega
        exact hq10 ⟨a - 2 * b, hsub.symm⟩
    have h3_ndvd : ¬ 3 ∣ ∑ d ∈ n.divisors, d := hnot_dvd_sn 3 h3_n (by decide) (by decide)
    have h25_ndvd : ¬ 25 ∣ ∑ d ∈ n.divisors, d := hnot_dvd_sn 25 h25_n (by decide) (by decide)
    have h13_ndvd : ¬ 13 ∣ ∑ d ∈ n.divisors, d := hnot_dvd_sn 13 h13_n (by decide) (by decide)
    have h17_ndvd : ¬ 17 ∣ ∑ d ∈ n.divisors, d := hnot_dvd_sn 17 h17_n (by decide) (by decide)
    have h43_ndvd : ¬ 43 ∣ ∑ d ∈ n.divisors, d := hnot_dvd_sn 43 h43_n (by decide) (by decide)
    have hbad_of_dvd : ∀ s, s ∣ ∑ d ∈ n.divisors, d → badDiv s = false := fun s hs => by
      have h1 : s % 3 ≠ 0 := fun h => h3_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs)
      have h2 : s % 25 ≠ 0 := fun h => h25_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs)
      have h3 : s % 13 ≠ 0 := fun h => h13_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs)
      have h4 : s % 17 ≠ 0 := fun h => h17_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs)
      have h5 : s % 43 ≠ 0 := fun h => h43_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs)
      unfold badDiv; simp [h1, h2, h3, h4, h5]
    have hM3_dvd_sn : ∑ d ∈ M3.divisors, d ∣ ∑ d ∈ n.divisors, d := by rw [hsn]; exact dvd_mul_right _ _
    have hM2_dvd_sn : ∑ d ∈ M2.divisors, d ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (by rw [hsM3]; exact dvd_mul_right _ _) hM3_dvd_sn
    have hM1_dvd_sn : ∑ d ∈ M1.divisors, d ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (by rw [hsM2]; exact dvd_mul_right _ _) hM2_dvd_sn
    have hM43_dvd_sn : ∑ d ∈ M43.divisors, d ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (by rw [hsM1]; exact dvd_mul_right _ _) hM1_dvd_sn
    have hM17_dvd_sn : ∑ d ∈ M17.divisors, d ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (by rw [hsM43]; exact dvd_mul_right _ _) hM43_dvd_sn
    have hM13_dvd_sn : ∑ d ∈ M13.divisors, d ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (by rw [hsM17]; exact dvd_mul_right _ _) hM17_dvd_sn
    have hM5_dvd_sn : ∑ d ∈ M5.divisors, d ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (by rw [hsM13]; exact dvd_mul_right _ _) hM13_dvd_sn
    have hbad_s3 : badDiv (∑ d ∈ M3.divisors, d) = false := hbad_of_dvd _ hM3_dvd_sn
    have hbad_s2 : badDiv (∑ d ∈ M2.divisors, d) = false := hbad_of_dvd _ hM2_dvd_sn
    have hbad_s1 : badDiv (∑ d ∈ M1.divisors, d) = false := hbad_of_dvd _ hM1_dvd_sn
    have hbad_s43 : badDiv (∑ d ∈ M43.divisors, d) = false := hbad_of_dvd _ hM43_dvd_sn
    have hbad_s17 : badDiv (∑ d ∈ M17.divisors, d) = false := hbad_of_dvd _ hM17_dvd_sn
    have hbad_s13 : badDiv (∑ d ∈ M13.divisors, d) = false := hbad_of_dvd _ hM13_dvd_sn
    have hbad_s5 : badDiv (∑ d ∈ M5.divisors, d) = false := hbad_of_dvd _ hM5_dvd_sn
    -- Size bound: e5 ≤ 12
    have he5_le12 : e5 ≤ 12 := by
      by_contra hgt
      have h5_13 : 5 ^ 13 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
      have h13 : 13 ≤ 13 ^ e13 := le_pow_of_pos (by decide) he13
      have h17 : 17 ≤ 17 ^ e17 := le_pow_of_pos (by decide) he17
      have h43 : 43 ≤ 43 ^ e43 := le_pow_of_pos (by decide) he43
      have hp1' : 79 ≤ p1 ^ a1 := le_trans hp1_ge (le_pow_of_pos (by clear * - hp1_ge; omega) ha1)
      have hp2' : 81 ≤ p2 ^ a2 := le_trans (by clear * - hp1_ge hp2_ge; omega)
        (le_pow_of_pos (by clear * - hp1_ge hp2_ge; omega) ha2)
      have hp3' : 83 ≤ p3 ^ a3 := le_trans (by clear * - hp1_ge hp2_ge hp3_ge; omega)
        (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge; omega) ha3)
      have hp4' : 85 ≤ p4 ^ a4 := le_trans (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega)
        (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega) ha4)
      have hle : 3 * 5 ^ 13 * 13 * 17 * 43 * 79 * 81 * 83 * 85 ≤
          3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_13) h13) h17) h43) hp1') hp2') hp3') hp4'
      have hbig : BOUND ≤ 3 * 5 ^ 13 * 13 * 17 * 43 * 79 * 81 * 83 * 85 := by
        dsimp only [BOUND]; norm_num
      clear * - hle hbig hn_lt; omega
    -- Deficiencies of M13, M17, M43, M1, M2, M3
    have hM2_pos : 0 < M2 := Nat.pos_of_mul_pos_right (show 0 < M2 * p3 ^ a3 by
      change 0 < M3; clear * - hM3_ge; omega)
    have hM1_pos : 0 < M1 := Nat.pos_of_mul_pos_right (show 0 < M1 * p2 ^ a2 by
      change 0 < M2; exact hM2_pos)
    have hM43_pos : 0 < M43 := Nat.pos_of_mul_pos_right (show 0 < M43 * p1 ^ a1 by
      change 0 < M1; exact hM1_pos)
    have hM17_pos : 0 < M17 := Nat.pos_of_mul_pos_right (show 0 < M17 * 43 ^ e43 by
      change 0 < M43; exact hM43_pos)
    have hM13_pos : 0 < M13 := Nat.pos_of_mul_pos_right (show 0 < M13 * 17 ^ e17 by
      change 0 < M17; exact hM17_pos)
    have hM2_lt_M3 : M2 < M3 := lt_mul_of_one_lt_right hM2_pos
      (lt_of_lt_of_le (by clear * - hp1_ge hp2_ge hp3_ge; omega)
        (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge; omega) ha3))
    have hM1_lt_M2 : M1 < M2 := lt_mul_of_one_lt_right hM1_pos
      (lt_of_lt_of_le (by clear * - hp1_ge hp2_ge; omega)
        (le_pow_of_pos (by clear * - hp1_ge hp2_ge; omega) ha2))
    have hM43_lt_M1 : M43 < M1 := lt_mul_of_one_lt_right hM43_pos
      (lt_of_lt_of_le (by clear * - hp1_ge; omega) (le_pow_of_pos (by clear * - hp1_ge; omega) ha1))
    have hM17_lt_M43 : M17 < M43 := lt_mul_of_one_lt_right hM17_pos
      (lt_of_lt_of_le (by decide : 1 < 43) (le_pow_of_pos (by decide) he43))
    have hM13_lt_M17 : M13 < M17 := lt_mul_of_one_lt_right hM13_pos
      (lt_of_lt_of_le (by decide : 1 < 17) (le_pow_of_pos (by decide) he17))
    have hM3_def : ∑ d ∈ M3.divisors, d < 2 * M3 :=
      deficient_mul_lt (dvd_mul_right M3 _) hM3_lt_n hdef
    have hM2_def : ∑ d ∈ M2.divisors, d < 2 * M2 :=
      deficient_mul_lt (dvd_trans (dvd_mul_right M2 _) (dvd_mul_right M3 _))
        (lt_trans hM2_lt_M3 hM3_lt_n) hdef
    have hM1_def : ∑ d ∈ M1.divisors, d < 2 * M1 :=
      deficient_mul_lt (dvd_trans (dvd_mul_right M1 _) (dvd_trans (dvd_mul_right M2 _) (dvd_mul_right M3 _)))
        (lt_trans (lt_trans hM1_lt_M2 hM2_lt_M3) hM3_lt_n) hdef
    have hM43_def : ∑ d ∈ M43.divisors, d < 2 * M43 :=
      deficient_mul_lt (dvd_trans (dvd_mul_right M43 _)
        (dvd_trans (dvd_mul_right M1 _) (dvd_trans (dvd_mul_right M2 _) (dvd_mul_right M3 _))))
        (lt_trans (lt_trans (lt_trans hM43_lt_M1 hM1_lt_M2) hM2_lt_M3) hM3_lt_n) hdef
    have hM17_def : ∑ d ∈ M17.divisors, d < 2 * M17 :=
      deficient_mul_lt (dvd_trans (dvd_mul_right M17 _) (dvd_trans (dvd_mul_right M43 _)
        (dvd_trans (dvd_mul_right M1 _) (dvd_trans (dvd_mul_right M2 _) (dvd_mul_right M3 _)))))
        (lt_trans (lt_trans (lt_trans (lt_trans hM17_lt_M43 hM43_lt_M1) hM1_lt_M2) hM2_lt_M3) hM3_lt_n) hdef
    have hM13_def : ∑ d ∈ M13.divisors, d < 2 * M13 :=
      deficient_mul_lt (dvd_trans (dvd_mul_right M13 _) (dvd_trans (dvd_mul_right M17 _)
        (dvd_trans (dvd_mul_right M43 _) (dvd_trans (dvd_mul_right M1 _)
          (dvd_trans (dvd_mul_right M2 _) (dvd_mul_right M3 _))))))
        (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans hM13_lt_M17 hM17_lt_M43) hM43_lt_M1) hM1_lt_M2) hM2_lt_M3) hM3_lt_n) hdef
    have hM1_gt1 : 1 < M1 := lt_of_le_of_lt (Nat.succ_le_of_lt hM43_pos) hM43_lt_M1
    have hM2_gt1 : 1 < M2 := lt_trans hM1_gt1 hM1_lt_M2
    have hM1_lt_s1 : M1 < ∑ d ∈ M1.divisors, d := lt_sum_divisors_of_gt_one hM1_gt1
    have hM2_lt_s2 : M2 < ∑ d ∈ M2.divisors, d := lt_sum_divisors_of_gt_one hM2_gt1
    have hsM5_eq : 4 * sigmaPE 5 e5 = ∑ d ∈ M5.divisors, d := hsM5.symm
    have hsM13_eq : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 = ∑ d ∈ M13.divisors, d := by rw [hsM13, hsM5]
    have hsM17_eq : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 = ∑ d ∈ M17.divisors, d := by
      rw [hsM17, hsM13, hsM5]
    have hsM43_eq : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43 =
        ∑ d ∈ M43.divisors, d := by
      rw [hsM43, hsM17, hsM13, hsM5]
    have hbad_s5' : badDiv (4 * sigmaPE 5 e5) = false := by rw [hsM5_eq]; exact hbad_s5
    have hbad_s13' : badDiv (4 * sigmaPE 5 e5 * sigmaPE 13 e13) = false := by rw [hsM13_eq]; exact hbad_s13
    have hbad_s17' : badDiv (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17) = false := by
      rw [hsM17_eq]; exact hbad_s17
    have hbad_s43' : badDiv (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43) = false := by
      rw [hsM43_eq]; exact hbad_s43
    have hM13_def' : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 < 2 * (3 * 5 ^ e5 * 13 ^ e13) := by
      rw [hsM13_eq]; exact hM13_def
    have hM17_def' : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 <
        2 * (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17) := by
      rw [hsM17_eq]; exact hM17_def
    have hM43_def' : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43 <
        2 * (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43) := by
      rw [hsM43_eq]; exact hM43_def
    have hab_e5 : 2 * (3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 17 e17 * sigmaPE 43 e43 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [hsM43_eq]
      rw [hsn, hsM3, hsM2, hsM1] at hab
      exact hab
    have hwalk1 := close_delta_e5 he5 he5_le12 he13 he17 he43 hp1_p hp1_odd hp1_ge hp1_le ha1
      hp2_ge ha2 hp3_ge ha3 hp4_ge ha4 hn_lt hbad_s5' hbad_s13' hbad_s17' hbad_s43'
      hM13_def' hM17_def' hM43_def' hab_e5
    rw [hsM43_eq] at hwalk1
    have hwalk1' :
        walkPow p1 ((p1 + 2) * (p1 + 4) * (p1 + 6)) (fun M1' s1' => checkM1 p1 M1' s1')
          M43 (∑ d ∈ M43.divisors, d) 6 (p1 ^ 1) (sigmaPE p1 1) = true := by
      simpa [pow_one, sigmaPE] using hwalk1
    have hlt1 : M43 * p1 ^ a1 * ((p1 + 2) * (p1 + 4) * (p1 + 6)) < BOUND := by
      have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp2_ge (le_pow_of_pos (by clear * - hp1_ge hp2_ge; omega) ha2)
      have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans (by clear * - hp2_ge hp3_ge; omega)
        (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge; omega) ha3)
      have h4 : p1 + 6 ≤ p4 ^ a4 := le_trans (by clear * - hp2_ge hp3_ge hp4_ge; omega)
        (le_pow_of_pos (by clear * - hp1_ge hp2_ge hp3_ge hp4_ge; omega) ha4)
      have hle : M43 * p1 ^ a1 * ((p1 + 2) * (p1 + 4) * (p1 + 6)) ≤ n := by
        calc M43 * p1 ^ a1 * ((p1 + 2) * (p1 + 4) * (p1 + 6))
            = M1 * (p1 + 2) * (p1 + 4) * (p1 + 6) := by dsimp only [M1]; ring
          _ ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h2) h3) h4
      exact lt_of_le_of_lt hle hn_lt
    have hdef1' : (∑ d ∈ M43.divisors, d) * sigmaPE p1 a1 < 2 * (M43 * p1 ^ a1) := by
      rw [← hsM1]; exact hM1_def
    have hchk1 := walkPow_sound p1 ((p1 + 2) * (p1 + 4) * (p1 + 6)) (fun M1' s1' => checkM1 p1 M1' s1')
      M43 (∑ d ∈ M43.divisors, d) (by clear * - hp1_ge; omega) 6 1 a1 hwalk1' ha1 hlt1 hdef1'
    rw [← hsM1] at hchk1
    have hbad_s2' : badDiv ((∑ d ∈ M1.divisors, d) * sigmaPE p2 a2) = false := by
      rw [← hsM2]; exact hbad_s2
    have hbad_s3' : badDiv ((∑ d ∈ M1.divisors, d) * sigmaPE p2 a2 * sigmaPE p3 a3) = false := by
      rw [← hsM2, ← hsM3]; exact hbad_s3
    have hM2_lt_s2' : M1 * p2 ^ a2 < (∑ d ∈ M1.divisors, d) * sigmaPE p2 a2 := by
      rw [← hsM2]; exact hM2_lt_s2
    have hdef2' : (∑ d ∈ M1.divisors, d) * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2) := by
      rw [← hsM2]; exact hM2_def
    have hdef3' : (∑ d ∈ M1.divisors, d) * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (M1 * p2 ^ a2 * p3 ^ a3) := by
      rw [← hsM2, ← hsM3]; exact hM3_def
    have hab' : 2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        (∑ d ∈ M1.divisors, d) * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [← hsM2, ← hsM3, ← hsn]; exact hab
    obtain ⟨hne2, hne10⟩ := checkM1_sound hchk1 hp1_ge hp2_p hp2_odd hp2_ge ha2
      hp3_p hp3_odd hp3_ge ha3 hp4_ge ha4
      hM1_lt_s1 hM1_def hbad_s1 hbad_s2' hbad_s3' hM2_lt_s2' hdef2' hdef3' hn_lt hab'
    rw [← hsM2, ← hsM3, ← hsn] at hne2 hne10
    change ∑ d ∈ n.divisors, d ≠ 2 * n + 2 at hne2
    change ∑ d ∈ n.divisors, d ≠ 2 * n + 10 at hne10
    rcases h2_10 with h2 | h10
    · exact hne2 (by clear * - hab h2; omega)
    · exact hne10 (by clear * - hab h10; omega)

end Erdos470Cutoff75H3Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hn_lt hn_weird hdef
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
  rcases ys4 with _ | ⟨_, _⟩
  · rcases hys_fold with ⟨hp1_ge75, _, hp1_p, hp1_odd, ha1,
      hp2_ge, _, hp2_p, hp2_odd, ha2,
      hp3_ge, _, hp3_p, hp3_odd, ha3,
      hp4_ge, _, hp4_p, hp4_odd, ha4, _⟩
    rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hxs
    rcases xs1 with _ | ⟨⟨q5, e5⟩, xs2⟩; · cases hxs; rename_i h; cases h
    rcases xs2 with _ | ⟨⟨q13, e13⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
    rcases xs3 with _ | ⟨⟨q17, e17⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
    rcases xs4 with _ | ⟨⟨q43, e43⟩, xs5⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
    rcases xs5 with _ | ⟨_, _⟩
    · rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, _, he3_eq⟩, hxs1⟩
      rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hq5, he5, _⟩, hxs2⟩
      rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hq13, he13, _⟩, hxs3⟩
      rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hq17, he17, _⟩, hxs4⟩
      rcases List.forall₂_cons.mp hxs4 with ⟨⟨_, hq43, he43, _⟩, _⟩
      dsimp only at hq3 he3_eq hq5 he5 hq13 he13 hq17 he17 hq43 he43
      have he3 : e3 = 1 := (he3_eq rfl).symm
      subst hq3; subst he3; subst hq5; subst hq13; subst hq17; subst hq43
      have hp1_ge79 : 79 ≤ p1 := by
        have h75 : p1 ≠ 75 := fun h => by subst h; exact absurd hp1_p (by norm_num)
        have h77 : p1 ≠ 77 := fun h => by subst h; exact absurd hp1_p (by norm_num)
        rcases hp1_odd with ⟨k, hk⟩
        clear * - hp1_ge75 h75 h77 hk; omega
      have hprod :
          n = 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, pow_one]
        ring
      rw [hprod] at hn_lt hn_weird hdef
      have hn_ltB : 3 * 5 ^ e5 * 13 ^ e13 * 17 ^ e17 * 43 ^ e43 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < Erdos470Cutoff75H3Proof.BOUND := by
        have hB : (10 : ℕ) ^ 21 = Erdos470Cutoff75H3Proof.BOUND := by
          dsimp only [Erdos470Cutoff75H3Proof.BOUND]; norm_num
        clear * - hn_lt hB; omega
      exact Erdos470Cutoff75H3Proof.close_box he5 he13 he17 he43
        hp1_p hp1_odd hp1_ge79 ha1
        hp2_p hp2_odd hp2_ge ha2
        hp3_p hp3_odd hp3_ge ha3
        hp4_p hp4_odd hp4_ge ha4
        hn_ltB hn_weird hdef
    · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  · simp at hys_len
