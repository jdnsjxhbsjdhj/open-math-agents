import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
# Cutoff-1785 Closure for `[(3,2,true),(5,2,true),(11,2,true),(67,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2`:
`closes [(3,2,true),(5,2,true),(11,2,true),(67,1,false)] 1785 3 (10 ^ 21)`.

## Proof structure
1. **Part A (`Δ = σ(n) - 2n ∈ {2, 22}` and `e67 = 1`, 100% symbolic):**
   - Multiplicative divisor-sum ratio bounds give `p1 ≤ 4196`, while `n < 10^21` gives `p2 ≤ 600000`
     and `p3 ≤ 200000000`.
   - `base27225_goodCov` certifies `GoodCov (27225).divisors 26351` (covering `[23, 26351]`).
   - Four coprime lifts (`goodCov_mul_prime_pow`) over `67^e67`, `p1^a1`, `p2^a2`, `p3^a3` yield
     `GoodCov n.divisors U` with `27225 · U = 26351 · n`.
   - Deficiency of `n / p3^a3` with `p3 ≥ 1789` forces `894 · Δ < n`, hence `Δ ≤ U` and `Δ < n`.
     By `n.Weird`, `Δ < 23`.
   - The bound `n < 10^21` forces `e67 ≤ 3`, `a1, a2, a3 ≤ 2`, and `a1 + a2 + a3 ≤ 4`, so at least
     two of `a1, a2, a3` equal `1`, yielding `4 ∣ σ(n)` and `Δ % 4 = 2`.
   - Explicit proper-divisor subsets `{1, 5}`, `{1, 9}`, `{5, 9}`, `{3, 15}` of `27225 ∣ n` eliminate
     `Δ ∈ {6, 10, 14, 18}`, forcing `Δ ∈ {2, 22}`.
   - From `3 ∣ n`, `5 ∣ n`, and `Δ ∈ {2, 22}`, neither `3` nor `5` divides `σ(n)`. Since
     `3 ∣ σ(67^2) = 4557` and `5 ∣ σ(67^3) = 305320`, this forces **`e67 = 1`**.
2. **Part B (`e67 = 1`, `Δ ∈ {2, 22}` → `False`):**
   - With `e67 = 1`, multiplicative bounds tighten to `p1 ≤ 3199` and `p2 ≤ 5304`.
   - Non-divisibility of `σ(n)` by `3, 5` (and `11` when `Δ = 2`) forces `p_i % 6 = 1` when `a_i = 1`
     and `p_i % 6 = 5` when `a_i = 2`, uniquely pinning `Δ = 22` for `(a1, a2, a3) = (1, 1, 1)` and
     `Δ = 2` for `(2, 1, 1)`, `(1, 2, 1)`, `(1, 1, 2)`.
   - For `a3 = 1`, `σ(n) = 2n + Δ` with `D = 2*A2 - S2 > 0` forces `D ∣ (S2 - Δ)` and `p3 = (S2 - Δ) / D`.
   - For `a3 = 2`, `S2 < D * p3 < S2 + D` uniquely forces `p3 = S2 / D + 1` and
     `D * p3^2 = S2 * (p3 + 1) - Δ`.
   - Ten compact `decide +kernel` shards over `checkTuple` eliminate every remaining `(p1, p2)` pair.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction blob `0fef609f138999326599bbc46357de45501b9743`.
- Adapts the pure-`ℕ` `sigmaPE` and `GoodCov` interval-lifting machinery from `@bdolan02`'s
  accepted Erdős #470 closures (including cutoff 775 H1 and cutoff 63 H2).
- Proof formalization of `H2`: `@bdolan02`.
-/

namespace Erdos470Cutoff1785H2

private def LIMIT : ℕ := 10 ^ 21
private def M67 : ℕ := 1824075
private def SM67 : ℕ := 3644732

/- ### Part 1: Pure-`ℕ` `sigmaPE`, multiplicative divisor sum, and pseudoperfect helper -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma base_le_pow {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  simp [sigmaPE, add_comm]

private lemma sigmaPE_two (p : ℕ) : sigmaPE p 2 = 1 + p + p * p := by
  simp [sigmaPE, pow_two]

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  have h : sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp [sigmaPE]; omega
    | succ k ih =>
      rw [sigmaPE, add_mul]
      have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p), ← pow_succ]
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h2]; omega
  omega

private lemma sigmaPE_ratio_lt_of_ge {p c : ℕ} (hc : 1 < c) (hcp : c ≤ p) (a : ℕ) :
    sigmaPE p a * (c - 1) < c * p ^ a := by
  have hp1 : 1 < p := lt_of_lt_of_le hc hcp
  have h1 : sigmaPE p a * (p - 1) < p * p ^ a := by
    simpa [pow_succ'] using sigmaPE_mul_pred_lt hp1 a
  have h2 : sigmaPE p a * (p - 1) * (c - 1) < p * p ^ a * (c - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (c - 1) ≤ c * (p - 1) := by
    have hpc : p * (c - 1) + p = p * c := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ c)]
    have hcp' : c * (p - 1) + c = c * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hcomm : p * c = c * p := mul_comm p c
    omega
  have h4 : p * p ^ a * (c - 1) ≤ c * p ^ a * (p - 1) := by
    calc p * p ^ a * (c - 1) = p ^ a * (p * (c - 1)) := by ring
      _ ≤ p ^ a * (c * (p - 1)) := Nat.mul_le_mul_left _ h3
      _ = c * p ^ a * (p - 1) := by ring
  have h5 : sigmaPE p a * (c - 1) * (p - 1) < c * p ^ a * (p - 1) := by
    have heq : sigmaPE p a * (c - 1) * (p - 1) = sigmaPE p a * (p - 1) * (c - 1) := by ring
    rw [heq]; exact lt_of_lt_of_le h2 h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_sub_eq {n : ℕ} (hn : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hprop : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private lemma subset_properDivisors_of_sum_lt {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.divisors) (hsum : ∑ d ∈ S, d < n) :
    S ⊆ n.properDivisors := by
  intro d hd
  have hmem := Nat.mem_divisors.mp (hS hd)
  rw [Nat.mem_properDivisors]
  refine ⟨hmem.1, ?_⟩
  have hle : d ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
  omega

/- ### Part 2: `GoodCov` over `[23, U]` and coprime prime-power lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s, 23 ≤ s → s ≤ U → HasSum D s

private def canMake : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => if d ≤ t then canMake ds (t - d) || canMake ds t else canMake ds t

private lemma canMake_sound {l : List ℕ} {t : ℕ} (hnd : l.Nodup) (h : canMake l t = true) :
    HasSum l.toFinset t := by
  induction l generalizing t with
  | nil =>
    simp only [canMake, beq_iff_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not, hds_nd⟩
    unfold canMake at h
    split_ifs at h with hle
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases ih hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d hSsub
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases ih hds_nd h2 with ⟨S, hSsub, hSsum⟩
        exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩
    · rcases ih hds_nd h with ⟨S, hSsub, hSsum⟩
      exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩

private def seed8List : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]
private def extra18List : List ℕ :=
  [45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075]

private lemma seed8_goodCov : GoodCov seed8List.toFinset 79 := by
  have hchk : (List.range 80).all (fun s => decide (s < 23) || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hlo hhi
  have hmem : s ∈ List.range 80 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hd_not : d ∉ D) (hd_le : d ≤ U - 22) :
    GoodCov (insert d D) (U + d) := by
  intro s hlo hhi
  by_cases hsU : s ≤ U
  · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · rcases hcov (s - d) (by omega) (by omega) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 22) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hnd : ds.Nodup)
    (hdisj : ∀ d ∈ ds, d ∉ D) (hchk : checkInsertChain U ds = true) :
    GoodCov (D ∪ ds.toFinset) (U + ds.sum) := by
  induction ds generalizing D U with
  | nil => simpa using hcov
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not_rest, hrest_nd⟩
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd_le, hrest_chk⟩
    have hd_notD : d ∉ D := hdisj d (List.mem_cons_self ..)
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hd_notD hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base27225_goodCov : GoodCov (27225 : ℕ).divisors 26351 := by
  have hchk : checkInsertChain 79 extra18List = true := by decide
  have hnd : extra18List.Nodup := by decide
  have hdisj : ∀ d ∈ extra18List, d ∉ seed8List.toFinset := by decide
  have hsum : 79 + extra18List.sum = 26351 := by decide
  have hcov := goodCov_chain seed8_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra18List.toFinset ⊆ (27225 : ℕ).divisors := by
    have hall : (seed8List ++ extra18List).all (fun d => decide (27225 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra18List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hlo hhi
  rcases hcov s hlo hhi with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma hasSum_disjoint_union {D1 D2 : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint D1 D2) (h1 : HasSum D1 a) (h2 : HasSum D2 b) :
    HasSum (D1 ∪ D2) (a + b) := by
  rcases h1 with ⟨S1, hS1, hs1⟩
  rcases h2 with ⟨S2, hS2, hs2⟩
  refine ⟨S1 ∪ S2, Finset.union_subset_union hS1 hS2, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hS1 hS2 hdisj), hs1, hs2]

private lemma hasSum_image_mul {D : Finset ℕ} {p a : ℕ} (hp : 0 < p) (h : HasSum D a) :
    HasSum (D.image (p * ·)) (p * a) := by
  rcases h with ⟨S, hS, hs⟩
  refine ⟨S.image (p * ·), Finset.image_subset_image hS, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne' hxy), ← Finset.mul_sum, hs]

private lemma goodCov_mul_prime_pow {m U p : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U)
    (hstep : 24 * p + 22 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  have hppos : 0 < p := hp.pos
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    have hpk_pos : 0 < p ^ k := Nat.pow_pos hppos
    have hUk_ge : U ≤ U * p ^ k := Nat.le_mul_of_pos_right U hpk_pos
    have hm_sub : m.divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      have hxd := Nat.dvd_of_mem_divisors hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hxd _, by positivity⟩
    have hprev_sub : (m * p ^ k).divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      have hxd := Nat.dvd_of_mem_divisors hx
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (k + 1) = (m * p ^ k) * p by rw [pow_succ]; ring]
      exact dvd_mul_of_dvd_left hxd p
    have himg_sub : (m * p ^ k).divisors.image (p * ·) ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (k + 1) = p * (m * p ^ k) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint m.divisors ((m * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hlo hhi
    by_cases hsU : s ≤ U * p ^ k
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · set r := (s - 23) % p
      set q := (s - 23) / p
      set t := 23 + r
      have hr_lt : r < p := Nat.mod_lt _ hppos
      have hdm : p * q + r = s - 23 := Nat.div_add_mod (s - 23) p
      have hs_eq : t + p * q = s := by omega
      have hq_lo : 23 ≤ q := by
        have h1 : p * 23 ≤ p * q := by omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have hq_hi : q ≤ U * p ^ k := by
        have h1 : p * q ≤ p * (U * p ^ k) := by
          have : p * (U * p ^ k) = U * p ^ (k + 1) := by rw [pow_succ]; ring
          omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have h1 : HasSum m.divisors t := hcov t (by omega) (by omega)
      have h2 : HasSum ((m * p ^ k).divisors.image (p * ·)) (p * q) :=
        hasSum_image_mul hppos (ih q hq_lo hq_hi)
      rcases hasSum_disjoint_union hdisj h1 h2 with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hm_sub himg_sub), by omega⟩

/- ### Part 3: Part A — Symbolic reduction to `Δ ∈ {2, 22}`, `e67 = 1`, `p1 ≤ 3199`, `p2 ≤ 5304` -/

private lemma p1_le_4196
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 4196 := by
  by_contra hgt
  have hp1_ge : 4197 ≤ p1 := by omega
  have hr67 := sigmaPE_ratio_lt_of_ge (p := 67) (c := 67) (by omega) (le_refl 67) e67
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 4197) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 4199) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 4201) (by omega) (by omega) a3
  have hm1 := Nat.mul_lt_mul'' hr67 hrp1
  have hm2 := Nat.mul_lt_mul'' hm1 hrp2
  have hm3 := Nat.mul_lt_mul'' hm2 hrp3
  have hconst : 53599 * (67 * 4197 * 4199 * 4201) ≤
      2 * 27225 * (66 * 4196 * 4198 * 4200) := by norm_num
  set Q := 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hscale : (∑ d ∈ n.divisors, d) * (66 * 4196 * 4198 * 4200) <
      2 * n * (66 * 4196 * 4198 * 4200) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (66 * 4196 * 4198 * 4200) =
        53599 * (sigmaPE 67 e67 * 66 * (sigmaPE p1 a1 * 4196) *
          (sigmaPE p2 a2 * 4198) * (sigmaPE p3 a3 * 4200)) := by
      rw [hsig_eq]; ring
    have hrhs_prod : 67 * 67 ^ e67 * (4197 * p1 ^ a1) * (4199 * p2 ^ a2) * (4201 * p3 ^ a3) =
        (67 * 4197 * 4199 * 4201) * Q := by
      dsimp only [Q]; ring
    have hlt1 : 53599 * (sigmaPE 67 e67 * 66 * (sigmaPE p1 a1 * 4196) *
        (sigmaPE p2 a2 * 4198) * (sigmaPE p3 a3 * 4200)) <
        53599 * ((67 * 4197 * 4199 * 4201) * Q) := by
      rw [← hrhs_prod]
      exact Nat.mul_lt_mul_of_pos_left hm3 (by omega)
    have hle2 : 53599 * ((67 * 4197 * 4199 * 4201) * Q) ≤
        2 * n * (66 * 4196 * 4198 * 4200) := by
      have hne : 2 * n * (66 * 4196 * 4198 * 4200) =
          (2 * 27225 * (66 * 4196 * 4198 * 4200)) * Q := by
        rw [hn_eq]; dsimp only [Q]; ring
      rw [hne, ← mul_assoc]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < 66 * 4196 * 4198 * 4200 by norm_num)
  omega

private lemma partA_goodCov
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 1785 ≤ p1) (hp1_hi : p1 ≤ 4196)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    ∃ U, GoodCov n.divisors U ∧ 27225 * U = 26351 * n := by
  have h67p : Nat.Prime 67 := by norm_num
  have hpow67 : 67 ≤ 67 ^ e67 := base_le_pow (by omega) he67
  have hpow1 : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hpow2 : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hpow3 : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hp2_hi : p2 ≤ 600000 := by
    by_contra hgt
    have h1 : 600001 ≤ p2 := by omega
    have h2 : 600001 ≤ p3 := by omega
    have hmul : 27225 * 67 * 1785 * 600001 * 600001 ≤ n := by
      rw [hn_eq]
      have ha : 27225 * 67 ≤ 27225 * 67 ^ e67 := Nat.mul_le_mul_left _ hpow67
      have hb : 27225 * 67 * 1785 ≤ 27225 * 67 ^ e67 * p1 ^ a1 :=
        Nat.mul_le_mul ha (le_trans hp1_lo hpow1)
      have hc : 27225 * 67 * 1785 * 600001 ≤ 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 :=
        Nat.mul_le_mul hb (le_trans h1 hpow2)
      exact Nat.mul_le_mul hc (le_trans h2 hpow3)
    have hbig : LIMIT ≤ 27225 * 67 * 1785 * 600001 * 600001 := by norm_num [LIMIT]
    omega
  have hp3_hi : p3 ≤ 200000000 := by
    by_contra hgt
    have h1 : 200000001 ≤ p3 := by omega
    have hmul : 27225 * 67 * 1785 * 1787 * 200000001 ≤ n := by
      rw [hn_eq]
      have ha : 27225 * 67 ≤ 27225 * 67 ^ e67 := Nat.mul_le_mul_left _ hpow67
      have hb : 27225 * 67 * 1785 ≤ 27225 * 67 ^ e67 * p1 ^ a1 :=
        Nat.mul_le_mul ha (le_trans hp1_lo hpow1)
      have hc : 27225 * 67 * 1785 * 1787 ≤ 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 :=
        Nat.mul_le_mul hb (le_trans (by omega) hpow2)
      exact Nat.mul_le_mul hc (le_trans h1 hpow3)
    have hbig : LIMIT ≤ 27225 * 67 * 1785 * 1787 * 200000001 := by norm_num [LIMIT]
    omega
  have hnd67 : ¬ 67 ∣ 27225 := by norm_num
  have hc1 := goodCov_mul_prime_pow (by norm_num) h67p hnd67 base27225_goodCov (by norm_num) e67
  have hU1_ge : 1765517 ≤ 26351 * 67 ^ e67 := by nlinarith
  have hnd_p1 : ¬ p1 ∣ 27225 * 67 ^ e67 := by
    intro hd
    rcases hp1.dvd_mul.mp hd with h1 | h2
    · have hle := Nat.le_of_dvd (by norm_num) h1
      have h1' : p1 ∣ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by simpa [show 27225 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 by norm_num] using h1
      rcases hp1.dvd_mul.mp h1' with h35 | h11
      · rcases hp1.dvd_mul.mp h35 with h3 | h5
        · have := hp1.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp1.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp1.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp1.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc2 := goodCov_mul_prime_pow (by positivity) hp1 hnd_p1 hc1 (by omega) a1
  have hU2_ge : 1765517 * 1785 ≤ 26351 * 67 ^ e67 * p1 ^ a1 :=
    Nat.mul_le_mul hU1_ge (le_trans hp1_lo hpow1)
  have hnd_p2 : ¬ p2 ∣ 27225 * 67 ^ e67 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · rcases hp2.dvd_mul.mp h1 with h27 | h67
      · have h27' : p2 ∣ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by simpa [show 27225 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 by norm_num] using h27
        rcases hp2.dvd_mul.mp h27' with h35 | h11
        · rcases hp2.dvd_mul.mp h35 with h3 | h5
          · have := hp2.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hp2.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp2.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp2.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hc3 := goodCov_mul_prime_pow (by positivity) hp2 hnd_p2 hc2 (by omega) a2
  have hU3_ge : 1765517 * 1785 * 1787 ≤ 26351 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU2_ge (le_trans (by omega) hpow2)
  have hnd_p3 : ¬ p3 ∣ 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · rcases hp3.dvd_mul.mp h1' with h27 | h67
        · have h27' : p3 ∣ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by simpa [show 27225 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 by norm_num] using h27
          rcases hp3.dvd_mul.mp h27' with h35 | h11
          · rcases hp3.dvd_mul.mp h35 with h3 | h5
            · have := hp3.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
            · have := hp3.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hp3.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp3.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hm4_pos : 0 < 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos hp1.pos)) (Nat.pow_pos hp2.pos)
  have hc4 := goodCov_mul_prime_pow hm4_pos hp3 hnd_p3 hc3 (by omega) a3
  refine ⟨26351 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, ?_, ?_⟩
  · simpa [hn_eq] using hc4
  · rw [hn_eq]; ring

private lemma contra_of_explicit_subset {n Δ : ℕ}
    (hn_pos : 0 < n) (hdvd27225 : 27225 ∣ n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hDelta : Δ = (∑ d ∈ n.divisors, d) - 2 * n)
    (hnp : ¬ n.Pseudoperfect)
    (S : Finset ℕ) (hS27 : ∀ d ∈ S, d ∣ 27225)
    (hSsum : ∑ d ∈ S, d = Δ) (hSlt : Δ < n) :
    False := by
  have hSsub : S ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans (hS27 d hd) hdvd27225, hn_pos.ne'⟩
  have hSprop : S ⊆ n.properDivisors :=
    subset_properDivisors_of_sum_lt hSsub (by omega)
  exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop (by omega))

private lemma exp_bounds
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1_lo : 1785 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    e67 ≤ 3 ∧ a1 ≤ 2 ∧ a2 ≤ 2 ∧ a3 ≤ 2 ∧ a1 + a2 + a3 ≤ 4 := by
  have hp2_lo : 1787 ≤ p2 := by omega
  have hp3_lo : 1789 ≤ p3 := by omega
  have hpow67 : 67 ≤ 67 ^ e67 := base_le_pow (by omega) he67
  have hpow1 : 1785 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 1787 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have hpow3 : 1789 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
  have he67_le : e67 ≤ 3 := by
    by_contra hgt
    have h4 : 67 ^ 4 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 27225 * 67 ^ 4 * 1785 * 1787 * 1789 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 27225 * 67 ^ 4 * 1785 * 1787 * 1789 := by norm_num [LIMIT]
    omega
  have ha1_le : a1 ≤ 2 := by
    by_contra hgt
    have h3 : 1785 ^ 3 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_lo 3) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 27225 * 67 * 1785 ^ 3 * 1787 * 1789 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow67) h3) hpow2) hpow3
    have hbig : LIMIT ≤ 27225 * 67 * 1785 ^ 3 * 1787 * 1789 := by norm_num [LIMIT]
    omega
  have ha2_le : a2 ≤ 2 := by
    by_contra hgt
    have h3 : 1787 ^ 3 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp2_lo 3) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 27225 * 67 * 1785 * 1787 ^ 3 * 1789 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow67) hpow1) h3) hpow3
    have hbig : LIMIT ≤ 27225 * 67 * 1785 * 1787 ^ 3 * 1789 := by norm_num [LIMIT]
    omega
  have ha3_le : a3 ≤ 2 := by
    by_contra hgt
    have h3 : 1789 ^ 3 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left hp3_lo 3) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 27225 * 67 * 1785 * 1787 * 1789 ^ 3 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow67) hpow1) hpow2) h3
    have hbig : LIMIT ≤ 27225 * 67 * 1785 * 1787 * 1789 ^ 3 := by norm_num [LIMIT]
    omega
  have hsum_le : a1 + a2 + a3 ≤ 4 := by
    by_contra hgt
    have hcases : (2 ≤ a1 ∧ 2 ≤ a2) ∨ (2 ≤ a1 ∧ 2 ≤ a3) ∨ (2 ≤ a2 ∧ 2 ≤ a3) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · have hp1sq : 1785 ^ 2 ≤ p1 ^ a1 :=
        le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by omega) h1)
      have hp2sq : 1787 ^ 2 ≤ p2 ^ a2 :=
        le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right (by omega) h2)
      have hmul : 27225 * 67 * 1785 ^ 2 * 1787 ^ 2 * 1789 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow67) hp1sq) hp2sq) hpow3
      have hbig : LIMIT ≤ 27225 * 67 * 1785 ^ 2 * 1787 ^ 2 * 1789 := by norm_num [LIMIT]
      omega
    · have hp1sq : 1785 ^ 2 ≤ p1 ^ a1 :=
        le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by omega) h1)
      have hp3sq : 1789 ^ 2 ≤ p3 ^ a3 :=
        le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right (by omega) h3)
      have hmul : 27225 * 67 * 1785 ^ 2 * 1787 * 1789 ^ 2 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow67) hp1sq) hpow2) hp3sq
      have hbig : LIMIT ≤ 27225 * 67 * 1785 ^ 2 * 1787 * 1789 ^ 2 := by norm_num [LIMIT]
      omega
    · have hp2sq : 1787 ^ 2 ≤ p2 ^ a2 :=
        le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right (by omega) h2)
      have hp3sq : 1789 ^ 2 ≤ p3 ^ a3 :=
        le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right (by omega) h3)
      have hmul : 27225 * 67 * 1785 * 1787 ^ 2 * 1789 ^ 2 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow67) hpow1) hp2sq) hp3sq
      have hbig : LIMIT ≤ 27225 * 67 * 1785 * 1787 ^ 2 * 1789 ^ 2 := by norm_num [LIMIT]
      omega
  exact ⟨he67_le, ha1_le, ha2_le, ha3_le, hsum_le⟩

private lemma mod4_two_of_dvd4_odd {sig n : ℕ}
    (h4 : 4 ∣ sig) (hodd : Odd n) (hab : 2 * n < sig) :
    (sig - 2 * n) % 4 = 2 := by
  rcases h4 with ⟨q, hq⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma partA_delta_lt_23
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 1785 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n) (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hnp : ¬ n.Pseudoperfect)
    (hdefA : 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2)) :
    (∑ d ∈ n.divisors, d) - 2 * n < 23 := by
  have hp1_hi : p1 ≤ 4196 := p1_le_4196 hp12 hp23 hn_eq hsig_eq hab
  rcases partA_goodCov he67 ha1 ha2 ha3 hp1 hp2 hp3 hp1_lo hp1_hi hp12 hp23 hn_eq hn_lt with
    ⟨U, hUcov, hUeq⟩
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hge
  have hlo : 23 ≤ Δ := by omega
  have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 1789) (by omega) (by omega) a3
  have hmul : (∑ d ∈ n.divisors, d) * 1788 < 2 * 1789 * n := by
    have hlhs : (∑ d ∈ n.divisors, d) * 1788 =
        (53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * 1788) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 1789 * n =
        (2 * (27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2)) * (1789 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul'' hdefA hr3
  have hDelta_le_U : Δ ≤ U := by
    have h1 : 894 * Δ < n := by omega
    have h2 : 27225 * Δ ≤ 26351 * n := by omega
    omega
  have hDelta_lt_n : Δ < n := by omega
  rcases hUcov Δ hlo hDelta_le_U with ⟨S, hSsub, hSsum⟩
  have hSprop : S ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hSsub (by omega)
  exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)

private lemma e67_eq_one_of_delta
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (he67_le : e67 ≤ 3)
    (hdvd27225 : 27225 ∣ n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDelta_2_22 : (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 22) :
    e67 = 1 := by
  have h3_dvd_n : 3 ∣ n := dvd_trans (by norm_num : 3 ∣ 27225) hdvd27225
  have h5_dvd_n : 5 ∣ n := dvd_trans (by norm_num : 5 ∣ 27225) hdvd27225
  have hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d := by
    rcases h3_dvd_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_22 with h | h <;> omega
  have hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d := by
    rcases h5_dvd_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_22 with h | h <;> omega
  have hcases : e67 = 1 ∨ e67 = 2 ∨ e67 = 3 := by omega
  rcases hcases with h | h | h
  · exact h
  · exfalso
    apply hnd3
    rw [hsig_eq, h]
    refine ⟨53599 * 1519 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, ?_⟩
    have hs2 : sigmaPE 67 2 = 3 * 1519 := by decide
    rw [hs2]; ring
  · exfalso
    apply hnd5
    rw [hsig_eq, h]
    refine ⟨53599 * 61064 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, ?_⟩
    have hs3 : sigmaPE 67 3 = 5 * 61064 := by decide
    rw [hs3]; ring

private lemma partA_delta_and_e67
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (he67_le : e67 ≤ 3) (hsum_le : a1 + a2 + a3 ≤ 4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1785 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdefA : 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2)) :
    let Δ := (∑ d ∈ n.divisors, d) - 2 * n
    (Δ = 2 ∨ Δ = 22) ∧ e67 = 1 := by
  have hab_ab : n.Abundant := hw.1
  have hnp : ¬ n.Pseudoperfect := hw.2
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos hp1.pos)) (Nat.pow_pos hp2.pos)) (Nat.pow_pos hp3.pos)
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hab_ab
    have h2 : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
    omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_lt_23 : Δ < 23 :=
    partA_delta_lt_23 he67 ha1 ha2 ha3 hp1 hp2 hp3 hp1_lo hp12 hp23 hn_eq hsig_eq
      hn_lt hn_pos hab hnp hdefA
  have h4_dvd_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    have htwo : (a1 = 1 ∧ a2 = 1) ∨ (a1 = 1 ∧ a3 = 1) ∨ (a2 = 1 ∧ a3 = 1) := by omega
    rcases hodd1 with ⟨k1, hk1⟩
    rcases hodd2 with ⟨k2, hk2⟩
    rcases hodd3 with ⟨k3, hk3⟩
    rcases htwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨53599 * sigmaPE 67 e67 * (k1 + 1) * (k2 + 1) * sigmaPE p3 a3, ?_⟩
      rw [hsig_eq, sigmaPE_one p1, sigmaPE_one p2, hk1, hk2]; ring
    · refine ⟨53599 * sigmaPE 67 e67 * (k1 + 1) * sigmaPE p2 a2 * (k3 + 1), ?_⟩
      rw [hsig_eq, sigmaPE_one p1, sigmaPE_one p3, hk1, hk3]; ring
    · refine ⟨53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * (k2 + 1) * (k3 + 1), ?_⟩
      rw [hsig_eq, sigmaPE_one p2, sigmaPE_one p3, hk2, hk3]; ring
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h27225 : Odd 27225 := ⟨13612, by norm_num⟩
    have h67 : Odd 67 := ⟨33, by norm_num⟩
    exact (((h27225.mul h67.pow).mul hodd1.pow).mul hodd2.pow).mul hodd3.pow
  have hDelta_mod4 : Δ % 4 = 2 := mod4_two_of_dvd4_odd h4_dvd_sig hodd_n hab
  have hdvd27225 : 27225 ∣ n := by
    rw [hn_eq]
    exact ⟨67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
  have h27225_le_n : 27225 ≤ n := Nat.le_of_dvd hn_pos hdvd27225
  have hDelta_cases : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 22 := by omega
  have hDelta_2_22 : Δ = 2 ∨ Δ = 22 := by
    rcases hDelta_cases with h | h | h | h | h | h
    · exact Or.inl h
    · exfalso
      exact contra_of_explicit_subset (Δ := Δ) hn_pos hdvd27225 hab rfl hnp ({1, 5} : Finset ℕ)
        (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num)
        (by change ∑ d ∈ ({1, 5} : Finset ℕ), d = Δ; rw [h]; decide) (by omega)
    · exfalso
      exact contra_of_explicit_subset (Δ := Δ) hn_pos hdvd27225 hab rfl hnp ({1, 9} : Finset ℕ)
        (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num)
        (by change ∑ d ∈ ({1, 9} : Finset ℕ), d = Δ; rw [h]; decide) (by omega)
    · exfalso
      exact contra_of_explicit_subset (Δ := Δ) hn_pos hdvd27225 hab rfl hnp ({5, 9} : Finset ℕ)
        (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num)
        (by change ∑ d ∈ ({5, 9} : Finset ℕ), d = Δ; rw [h]; decide) (by omega)
    · exfalso
      exact contra_of_explicit_subset (Δ := Δ) hn_pos hdvd27225 hab rfl hnp ({3, 15} : Finset ℕ)
        (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num)
        (by change ∑ d ∈ ({3, 15} : Finset ℕ), d = Δ; rw [h]; decide) (by omega)
    · exact Or.inr h
  exact ⟨hDelta_2_22, e67_eq_one_of_delta he67 he67_le hdvd27225 hab hsig_eq hDelta_2_22⟩

private lemma p1_le_3199
    {a1 a2 a3 p1 p2 p3 n : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 3199 := by
  by_contra hgt
  have hp1_ge : 3200 ≤ p1 := by omega
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 3200) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 3202) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 3204) (by omega) (by omega) a3
  have hm1 := Nat.mul_lt_mul'' hrp1 hrp2
  have hm2 := Nat.mul_lt_mul'' hm1 hrp3
  have hconst : SM67 * (3200 * 3202 * 3204) ≤ 2 * M67 * (3199 * 3201 * 3203) := by
    norm_num [SM67, M67]
  set Q := p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hscale : (∑ d ∈ n.divisors, d) * (3199 * 3201 * 3203) <
      2 * n * (3199 * 3201 * 3203) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (3199 * 3201 * 3203) =
        SM67 * (sigmaPE p1 a1 * 3199 * (sigmaPE p2 a2 * 3201) * (sigmaPE p3 a3 * 3203)) := by
      rw [hsig_eq]; ring
    have hrhs_prod : 3200 * p1 ^ a1 * (3202 * p2 ^ a2) * (3204 * p3 ^ a3) =
        (3200 * 3202 * 3204) * Q := by
      dsimp only [Q]; ring
    have hlt1 : SM67 * (sigmaPE p1 a1 * 3199 * (sigmaPE p2 a2 * 3201) * (sigmaPE p3 a3 * 3203)) <
        SM67 * ((3200 * 3202 * 3204) * Q) := by
      rw [← hrhs_prod]
      exact Nat.mul_lt_mul_of_pos_left hm2 (by norm_num [SM67])
    have hle2 : SM67 * ((3200 * 3202 * 3204) * Q) ≤ 2 * n * (3199 * 3201 * 3203) := by
      have hne : 2 * n * (3199 * 3201 * 3203) = (2 * M67 * (3199 * 3201 * 3203)) * Q := by
        rw [hn_eq]; dsimp only [Q]; ring
      rw [hne, ← mul_assoc]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < 3199 * 3201 * 3203 by norm_num)
  omega

private lemma p2_le_5304
    {a1 a2 a3 p1 p2 p3 n : ℕ}
    (hp1_lo : 1785 ≤ p1) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p2 ≤ 5304 := by
  by_contra hgt
  have hp2_ge : 5305 ≤ p2 := by omega
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 1785) (by omega) hp1_lo a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 5305) (by omega) hp2_ge a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 5307) (by omega) (by omega) a3
  have hm1 := Nat.mul_lt_mul'' hrp1 hrp2
  have hm2 := Nat.mul_lt_mul'' hm1 hrp3
  have hconst : SM67 * (1785 * 5305 * 5307) ≤ 2 * M67 * (1784 * 5304 * 5306) := by
    norm_num [SM67, M67]
  set Q := p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hscale : (∑ d ∈ n.divisors, d) * (1784 * 5304 * 5306) <
      2 * n * (1784 * 5304 * 5306) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (1784 * 5304 * 5306) =
        SM67 * (sigmaPE p1 a1 * 1784 * (sigmaPE p2 a2 * 5304) * (sigmaPE p3 a3 * 5306)) := by
      rw [hsig_eq]; ring
    have hrhs_prod : 1785 * p1 ^ a1 * (5305 * p2 ^ a2) * (5307 * p3 ^ a3) =
        (1785 * 5305 * 5307) * Q := by
      dsimp only [Q]; ring
    have hlt1 : SM67 * (sigmaPE p1 a1 * 1784 * (sigmaPE p2 a2 * 5304) * (sigmaPE p3 a3 * 5306)) <
        SM67 * ((1785 * 5305 * 5307) * Q) := by
      rw [← hrhs_prod]
      exact Nat.mul_lt_mul_of_pos_left hm2 (by norm_num [SM67])
    have hle2 : SM67 * ((1785 * 5305 * 5307) * Q) ≤ 2 * n * (1784 * 5304 * 5306) := by
      have hne : 2 * n * (1784 * 5304 * 5306) = (2 * M67 * (1784 * 5304 * 5306)) * Q := by
        rw [hn_eq]; dsimp only [Q]; ring
      rw [hne, ← mul_assoc]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < 1784 * 5304 * 5306 by norm_num)
  omega

/- ### Part 4: Part B — Modular pinning, candidate lists, and 10 compact `decide +kernel` shards -/

private def smallPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def notDivSmall (p : ℕ) : Bool :=
  smallPrimes.all (fun q => p % q != 0)

private lemma notDivSmall_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1785 ≤ p) :
    notDivSmall p = true := by
  unfold notDivSmall
  rw [List.all_eq_true]
  intro q hq
  have hq_bounds : 2 ≤ q ∧ q ≤ 71 := by
    have hall : smallPrimes.all (fun x => decide (2 ≤ x ∧ x ≤ 71)) = true := by decide
    have h1 := List.all_eq_true.mp hall q hq
    simpa [decide_eq_true_eq] using h1
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private def predA1D22 (p : ℕ) : Bool :=
  notDivSmall p && (p % 5 != 4)

private def predA1D2 (p : ℕ) : Bool :=
  notDivSmall p && (p % 5 != 4) && (p % 11 != 10)

private def predA2 (p : ℕ) : Bool :=
  notDivSmall p

private def candsStep6 (start : ℕ) (pred : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let p := start + 6 * k
    if pred p then p :: candsStep6 start pred k else candsStep6 start pred k

private lemma mem_candsStep6 {start : ℕ} {pred : ℕ → Bool} {n p : ℕ}
    (hlo : start ≤ p) (hhi : p < start + 6 * n) (hmod : (p - start) % 6 = 0)
    (hpred : pred p = true) :
    p ∈ candsStep6 start pred n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [candsStep6]
    by_cases hlt : p < start + 6 * k
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact ih hlt
    · have heq : p = start + 6 * k := by omega
      subst heq
      simp [hpred]

private lemma p3_eq_div_add_one {D S2 p3 Δ : ℕ}
    (hD : 0 < D) (hp3 : 1 ≤ p3) (hΔ : Δ < S2)
    (heq : D * (p3 * p3) + Δ = S2 * (p3 + 1)) :
    p3 = S2 / D + 1 := by
  have h1 : S2 < D * p3 := by
    by_contra hle
    have hle' : D * p3 ≤ S2 := by omega
    have hmul : D * (p3 * p3) ≤ S2 * p3 := by
      have : D * (p3 * p3) = (D * p3) * p3 := by ring
      rw [this]
      exact Nat.mul_le_mul_right p3 hle'
    nlinarith
  have h2 : D * p3 < S2 + D := by
    by_contra hge
    have hge' : S2 + D ≤ D * p3 := by omega
    have hsub : S2 ≤ D * (p3 - 1) := by
      have : D * (p3 - 1) + D = D * p3 := by
        rw [← mul_add_one, Nat.sub_add_cancel hp3]
      omega
    have hmul : S2 * p3 ≤ D * (p3 - 1) * p3 := Nat.mul_le_mul_right p3 hsub
    have hsplit : D * (p3 * p3) = D * (p3 - 1) * p3 + D * p3 := by
      have : (p3 - 1) * p3 + p3 = p3 * p3 := by
        calc (p3 - 1) * p3 + p3 = (p3 - 1 + 1) * p3 := by ring
          _ = p3 * p3 := by rw [Nat.sub_add_cancel hp3]
      calc D * (p3 * p3) = D * ((p3 - 1) * p3 + p3) := by rw [this]
        _ = D * (p3 - 1) * p3 + D * p3 := by ring
    nlinarith
  have hdm : D * (S2 / D) + S2 % D = S2 := Nat.div_add_mod S2 D
  have hrm : S2 % D < D := Nat.mod_lt S2 hD
  have hgt : S2 / D < p3 := by
    by_contra hle
    have hmul : D * p3 ≤ D * (S2 / D) := Nat.mul_le_mul_left D (by omega)
    omega
  have hle : p3 ≤ S2 / D + 1 := by
    by_contra hgt'
    have hmul : D * (S2 / D + 2) ≤ D * p3 := Nat.mul_le_mul_left D (by omega)
    have hmul' : D * (S2 / D + 2) = D * (S2 / D) + 2 * D := by ring
    omega
  omega

private def pow12 (p a : ℕ) : ℕ := if a == 1 then p else p * p
private def sig12 (p a : ℕ) : ℕ := if a == 1 then p + 1 else 1 + p + p * p

private lemma pow12_eq {p a : ℕ} (ha : a = 1 ∨ a = 2) : pow12 p a = p ^ a := by
  rcases ha with rfl | rfl <;> simp [pow12, pow_two]

private lemma sig12_eq {p a : ℕ} (ha : a = 1 ∨ a = 2) : sig12 p a = sigmaPE p a := by
  rcases ha with rfl | rfl
  · simp [sig12, sigmaPE_one]
  · simp [sig12, sigmaPE_two]

private def checkPair (a2 a3 delta A1 S1 p1 p2 : ℕ) : Bool :=
  if p2 ≤ p1 then true
  else
    let A2 := A1 * pow12 p2 a2
    let S2 := S1 * sig12 p2 a2
    if 2 * A2 ≤ S2 then true
    else
      let D := 2 * A2 - S2
      if a3 == 1 then
        if S2 ≤ D * (p2 + 2) then true
        else if (S2 - delta) % D != 0 then true
        else
          let p3 := (S2 - delta) / D
          !(p2 < p3 && A2 * p3 < LIMIT)
      else
        if S2 * (p2 + 3) ≤ D * (p2 + 2) * (p2 + 2) then true
        else
          let p3 := S2 / D + 1
          !(p2 < p3 && D * p3 * p3 == S2 * (p3 + 1) - delta && A2 * p3 * p3 < LIMIT)

private def checkTuple (c1 c2 : List ℕ) (a1 a2 a3 delta : ℕ) : Bool :=
  c1.all fun p1 =>
    let A1 := M67 * pow12 p1 a1
    let S1 := SM67 * sig12 p1 a1
    c2.all (checkPair a2 a3 delta A1 S1 p1)

private lemma checkPair_sound
    {a1 a2 a3 delta p1 p2 p3 : ℕ}
    (ha1 : a1 = 1 ∨ a1 = 2) (ha2 : a2 = 1 ∨ a2 = 2) (ha3 : a3 = 1 ∨ a3 = 2)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hΔ_pos : 0 < delta) (hΔ_lt : delta < SM67 * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hdef2 : SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M67 * p1 ^ a1 * p2 ^ a2))
    (hsig_eq : SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + delta)
    (hn_lt : M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkPair a2 a3 delta (M67 * pow12 p1 a1) (SM67 * sig12 p1 a1) p1 p2 = true) :
    False := by
  set A2 := M67 * p1 ^ a1 * p2 ^ a2
  set S2 := SM67 * sigmaPE p1 a1 * sigmaPE p2 a2
  have hA2 : M67 * pow12 p1 a1 * pow12 p2 a2 = A2 := by
    simp only [A2, pow12_eq ha1, pow12_eq ha2]
  have hS2 : SM67 * sig12 p1 a1 * sig12 p2 a2 = S2 := by
    simp only [S2, sig12_eq ha1, sig12_eq ha2]
  unfold checkPair at hchk
  simp only [hA2, hS2] at hchk
  have hnot_le1 : ¬ p2 ≤ p1 := by omega
  have hnot_le2 : ¬ 2 * A2 ≤ S2 := by omega
  rw [if_neg hnot_le1, if_neg hnot_le2] at hchk
  set D := 2 * A2 - S2
  have hD_pos : 0 < D := by omega
  rcases ha3 with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at hchk
    have hmain : D * p3 = S2 - delta := by
      have h1 : S2 * (p3 + 1) = 2 * (A2 * p3) + delta := by
        simpa [A2, S2, sigmaPE_one, pow_one, mul_assoc] using hsig_eq
      have h2 : (D + S2) * p3 = 2 * A2 * p3 := by
        rw [show D + S2 = 2 * A2 by omega]
      have h3 : D * p3 + delta = S2 := by nlinarith
      omega
    have hnot_small : ¬ S2 ≤ D * (p2 + 2) := by
      have h1 : D * (p2 + 2) ≤ D * p3 := Nat.mul_le_mul_left D hp23
      omega
    rw [if_neg hnot_small] at hchk
    have hmod0 : (S2 - delta) % D = 0 := by
      rw [← hmain, mul_comm, Nat.mul_mod_left]
    have hnot_mod : ¬ ((S2 - delta) % D != 0) = true := by
      simp [hmod0]
    rw [if_neg hnot_mod] at hchk
    have hdiv : (S2 - delta) / D = p3 := by
      rw [← hmain, Nat.mul_div_right p3 hD_pos]
    rw [hdiv] at hchk
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have hlt_lim : A2 * p3 < LIMIT := by
      simpa [A2, pow_one, mul_assoc] using hn_lt
    rcases hchk with h1 | h2 <;> omega
  · simp only [show ((2 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
    have hmain : D * (p3 * p3) + delta = S2 * (p3 + 1) := by
      have h1 : S2 * (1 + p3 + p3 * p3) = 2 * (A2 * (p3 * p3)) + delta := by
        simpa [A2, S2, sigmaPE_two, pow_two, mul_assoc] using hsig_eq
      have h2 : (D + S2) * (p3 * p3) = 2 * A2 * (p3 * p3) := by
        rw [show D + S2 = 2 * A2 by omega]
      nlinarith
    have hnot_small : ¬ S2 * (p2 + 3) ≤ D * (p2 + 2) * (p2 + 2) := by
      have hmono : (p2 + 2) * (p2 + 2) * (p3 + 1) ≤ p3 * p3 * (p2 + 3) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp23
        have : (p2 + 2 + k) * (p2 + 2 + k) * (p2 + 3) =
            (p2 + 2) * (p2 + 2) * (p2 + 2 + k + 1) +
            k * ((p2 + 2) * (p2 + 4) + k * (p2 + 3)) := by ring
        omega
      have h1 : D * ((p2 + 2) * (p2 + 2) * (p3 + 1)) ≤ D * (p3 * p3 * (p2 + 3)) :=
        Nat.mul_le_mul_left D hmono
      have h2 : D * (p3 * p3) < S2 * (p3 + 1) := by omega
      have h3 : D * (p3 * p3) * (p2 + 3) < S2 * (p3 + 1) * (p2 + 3) :=
        Nat.mul_lt_mul_of_pos_right h2 (by omega)
      have h4 : D * (p2 + 2) * (p2 + 2) * (p3 + 1) < S2 * (p2 + 3) * (p3 + 1) := by
        have ha : D * (p2 + 2) * (p2 + 2) * (p3 + 1) = D * ((p2 + 2) * (p2 + 2) * (p3 + 1)) := by ring
        have hb : D * (p3 * p3 * (p2 + 3)) = D * (p3 * p3) * (p2 + 3) := by ring
        have hc : S2 * (p3 + 1) * (p2 + 3) = S2 * (p2 + 3) * (p3 + 1) := by ring
        omega
      have h5 : D * (p2 + 2) * (p2 + 2) < S2 * (p2 + 3) := Nat.lt_of_mul_lt_mul_right h4
      omega
    rw [if_neg hnot_small] at hchk
    have hp3_eq : p3 = S2 / D + 1 := p3_eq_div_add_one hD_pos (by omega) hΔ_lt hmain
    rw [← hp3_eq] at hchk
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at hchk
    have hmul_eq : D * p3 * p3 = S2 * (p3 + 1) - delta := by
      have : D * p3 * p3 = D * (p3 * p3) := by ring
      omega
    have hlt_lim : A2 * p3 * p3 < LIMIT := by
      have : A2 * p3 * p3 = A2 * p3 ^ 2 := by rw [pow_two]; ring
      rw [this]
      exact hn_lt
    rcases hchk with (h1 | h2) | h3
    · omega
    · exact h2 hmul_eq
    · omega

private lemma checkTuple_sound
    {c1 c2 : List ℕ} {a1 a2 a3 delta p1 p2 p3 : ℕ}
    (ha1 : a1 = 1 ∨ a1 = 2) (ha2 : a2 = 1 ∨ a2 = 2) (ha3 : a3 = 1 ∨ a3 = 2)
    (hp1_mem : p1 ∈ c1) (hp2_mem : p2 ∈ c2)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hΔ_pos : 0 < delta) (hΔ_lt : delta < SM67 * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hdef2 : SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M67 * p1 ^ a1 * p2 ^ a2))
    (hsig_eq : SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + delta)
    (hn_lt : M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkTuple c1 c2 a1 a2 a3 delta = true) :
    False := by
  have h1 := List.all_eq_true.mp hchk p1 hp1_mem
  have h2 := List.all_eq_true.mp h1 p2 hp2_mem
  exact checkPair_sound ha1 ha2 ha3 hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq hn_lt h2

private def c2A1D22 : List ℕ := candsStep6 1789 predA1D22 586
private def c2A1D2 : List ℕ := candsStep6 1789 predA1D2 586
private def c2A2 : List ℕ := candsStep6 1787 predA2 587

private lemma shard_111_a : checkTuple (candsStep6 1789 predA1D22 118) c2A1D22 1 1 1 22 = true := by
  decide +kernel
private lemma shard_111_b : checkTuple (candsStep6 2497 predA1D22 118) c2A1D22 1 1 1 22 = true := by
  decide +kernel

private lemma shard_211_a : checkTuple (candsStep6 1787 predA2 79) c2A1D2 2 1 1 2 = true := by
  decide +kernel
private lemma shard_211_b : checkTuple (candsStep6 2261 predA2 79) c2A1D2 2 1 1 2 = true := by
  decide +kernel
private lemma shard_211_c : checkTuple (candsStep6 2735 predA2 78) c2A1D2 2 1 1 2 = true := by
  decide +kernel

private lemma shard_121_a : checkTuple (candsStep6 1789 predA1D2 79) c2A2 1 2 1 2 = true := by
  decide +kernel
private lemma shard_121_b : checkTuple (candsStep6 2263 predA1D2 79) c2A2 1 2 1 2 = true := by
  decide +kernel
private lemma shard_121_c : checkTuple (candsStep6 2737 predA1D2 78) c2A2 1 2 1 2 = true := by
  decide +kernel

private lemma shard_112_a : checkTuple (candsStep6 1789 predA1D2 118) c2A1D2 1 1 2 2 = true := by
  decide +kernel
private lemma shard_112_b : checkTuple (candsStep6 2497 predA1D2 118) c2A1D2 1 1 2 2 = true := by
  decide +kernel

private lemma mod6_one_of_mod2_mod3 {p : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 = 1) : p % 6 = 1 := by
  omega

private lemma mod3_one_of_ne0 {p : ℕ} (h0 : p % 3 ≠ 0) (h1 : (p + 1) % 3 ≠ 0) : p % 3 = 1 := by
  omega

private lemma prime_mod_a1 {p sig : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hlo : 1785 ≤ p)
    (hdvd : p + 1 ∣ sig) (hnd3 : ¬ 3 ∣ sig) (hnd5 : ¬ 5 ∣ sig) :
    p % 6 = 1 ∧ p % 5 ≠ 4 := by
  have hnd3p : ¬ 3 ∣ p + 1 := fun h => hnd3 (dvd_trans h hdvd)
  have hnd5p : ¬ 5 ∣ p + 1 := fun h => hnd5 (dvd_trans h hdvd)
  have hnd3_self : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  have h3a : (p + 1) % 3 ≠ 0 := fun h => hnd3p (Nat.dvd_of_mod_eq_zero h)
  have h3b : p % 3 ≠ 0 := fun h => hnd3_self (Nat.dvd_of_mod_eq_zero h)
  have h5a : (p + 1) % 5 ≠ 0 := fun h => hnd5p (Nat.dvd_of_mod_eq_zero h)
  rcases hodd with ⟨k, hk⟩
  have hp2 : p % 2 = 1 := by omega
  have hp3 : p % 3 = 1 := mod3_one_of_ne0 h3b h3a
  refine ⟨mod6_one_of_mod2_mod3 hp2 hp3, ?_⟩
  omega

private lemma prime_mod11_a1 {p sig : ℕ}
    (hdvd : p + 1 ∣ sig) (hnd11 : ¬ 11 ∣ sig) :
    p % 11 ≠ 10 := by
  have hnd : ¬ 11 ∣ p + 1 := fun h => hnd11 (dvd_trans h hdvd)
  have h11a : (p + 1) % 11 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  omega

private lemma prime_mod_a2 {p sig : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hlo : 1785 ≤ p)
    (hdvd : 1 + p + p * p ∣ sig) (hnd3 : ¬ 3 ∣ sig) :
    p % 6 = 5 := by
  have hnd3p : ¬ 3 ∣ 1 + p + p * p := fun h => hnd3 (dvd_trans h hdvd)
  have hnd3_self : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  rcases hodd with ⟨k, hk⟩
  by_contra hne
  have hmod1 : p % 3 = 1 := by omega
  apply hnd3p
  have h1 : 1 + p + p * p = 3 * (3 * (p / 3) * (p / 3) + 3 * (p / 3) + 1) := by
    have : p = 3 * (p / 3) + 1 := by omega
    nlinarith
  exact ⟨3 * (p / 3) * (p / 3) + 3 * (p / 3) + 1, h1⟩

private lemma mul4_mod3 {a b c d ra rb rc rd : ℕ}
    (ha : a % 3 = ra) (hb : b % 3 = rb) (hc : c % 3 = rc) (hd : d % 3 = rd) :
    (a * b * c * d) % 3 = (ra * rb * rc * rd) % 3 := by
  have hrc : rc % 3 = rc := by rw [← hc, Nat.mod_mod]
  have hrd : rd % 3 = rd := by rw [← hd, Nat.mod_mod]
  have h1 : (a * b) % 3 = (ra * rb) % 3 := by rw [Nat.mul_mod a b, ha, hb]
  have h2 : (a * b * c) % 3 = (ra * rb * rc) % 3 := by
    rw [Nat.mul_mod (a * b) c, h1, hc, Nat.mul_mod (ra * rb) rc, hrc]
  rw [Nat.mul_mod (a * b * c) d, h2, hd, Nat.mul_mod (ra * rb * rc) rd, hrd]

private lemma partB_111
    {p1 p2 p3 Δ n : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1785 ≤ p1) (hp1_hi : p1 ≤ 3199) (hp2_hi : p2 ≤ 5304)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hsig_eq : ∑ d ∈ n.divisors, d = SM67 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1)
    (hsig_eq' : SM67 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 =
      2 * (M67 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1) + Δ)
    (hn_lt' : M67 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 < LIMIT)
    (hDelta_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_pos : 0 < Δ)
    (hΔ_lt : Δ < SM67 * sigmaPE p1 1 * sigmaPE p2 1)
    (hdef2 : SM67 * sigmaPE p1 1 * sigmaPE p2 1 < 2 * (M67 * p1 ^ 1 * p2 ^ 1))
    (hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d) (hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d)
    (hsig_mod3_eq : (∑ d ∈ n.divisors, d) % 3 = Δ % 3)
    (hnds1 : notDivSmall p1 = true) (hnds2 : notDivSmall p2 = true) :
    False := by
  have hm1 := prime_mod_a1 hp1 hodd1 hp1_lo
    ⟨SM67 * sigmaPE p2 1 * sigmaPE p3 1, by rw [hsig_eq, sigmaPE_one p1]; ring⟩ hnd3 hnd5
  have hm2 := prime_mod_a1 hp2 hodd2 (by omega)
    ⟨SM67 * sigmaPE p1 1 * sigmaPE p3 1, by rw [hsig_eq, sigmaPE_one p2]; ring⟩ hnd3 hnd5
  have hm3 := prime_mod_a1 hp3 hodd3 (by omega)
    ⟨SM67 * sigmaPE p1 1 * sigmaPE p2 1, by rw [hsig_eq, sigmaPE_one p3]; ring⟩ hnd3 hnd5
  have hΔ22 : Δ = 22 := by
    have hmod : (∑ d ∈ n.divisors, d) % 3 = 1 := by
      rw [hsig_eq, sigmaPE_one p1, sigmaPE_one p2, sigmaPE_one p3]
      have hSM : SM67 % 3 = 2 := by decide
      have hp1m : (p1 + 1) % 3 = 2 := by omega
      have hp2m : (p2 + 1) % 3 = 2 := by omega
      have hp3m : (p3 + 1) % 3 = 2 := by omega
      rw [mul4_mod3 hSM hp1m hp2m hp3m]
    rcases hDelta_2_22 with h | h <;> omega
  subst hΔ22
  have hpr1 : predA1D22 p1 = true := by
    simp only [predA1D22, hnds1, Bool.true_and, bne_iff_ne, ne_eq]; exact hm1.2
  have hpr2 : predA1D22 p2 = true := by
    simp only [predA1D22, hnds2, Bool.true_and, bne_iff_ne, ne_eq]; exact hm2.2
  have hp2_mem : p2 ∈ c2A1D22 :=
    mem_candsStep6 (by omega) (by omega) (by omega) hpr2
  by_cases hlt : p1 < 2497
  · exact checkTuple_sound (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
      hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_111_a
  · exact checkTuple_sound (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
      hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_111_b

private lemma partB_211
    {p1 p2 p3 Δ n : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1785 ≤ p1) (hp1_hi : p1 ≤ 3199) (hp2_hi : p2 ≤ 5304)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hsig_eq : ∑ d ∈ n.divisors, d = SM67 * sigmaPE p1 2 * sigmaPE p2 1 * sigmaPE p3 1)
    (hsig_eq' : SM67 * sigmaPE p1 2 * sigmaPE p2 1 * sigmaPE p3 1 =
      2 * (M67 * p1 ^ 2 * p2 ^ 1 * p3 ^ 1) + Δ)
    (hn_lt' : M67 * p1 ^ 2 * p2 ^ 1 * p3 ^ 1 < LIMIT)
    (hDelta_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_pos : 0 < Δ)
    (hΔ_lt : Δ < SM67 * sigmaPE p1 2 * sigmaPE p2 1)
    (hdef2 : SM67 * sigmaPE p1 2 * sigmaPE p2 1 < 2 * (M67 * p1 ^ 2 * p2 ^ 1))
    (hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d) (hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d)
    (hnd11_of_2 : Δ = 2 → ¬ 11 ∣ ∑ d ∈ n.divisors, d)
    (hsig_mod3_eq : (∑ d ∈ n.divisors, d) % 3 = Δ % 3)
    (hnds1 : notDivSmall p1 = true) (hnds2 : notDivSmall p2 = true) :
    False := by
  have hm1 := prime_mod_a2 hp1 hodd1 hp1_lo
    ⟨SM67 * sigmaPE p2 1 * sigmaPE p3 1, by rw [hsig_eq, sigmaPE_two p1]; ring⟩ hnd3
  have hm2 := prime_mod_a1 hp2 hodd2 (by omega)
    ⟨SM67 * sigmaPE p1 2 * sigmaPE p3 1, by rw [hsig_eq, sigmaPE_one p2]; ring⟩ hnd3 hnd5
  have hm3 := prime_mod_a1 hp3 hodd3 (by omega)
    ⟨SM67 * sigmaPE p1 2 * sigmaPE p2 1, by rw [hsig_eq, sigmaPE_one p3]; ring⟩ hnd3 hnd5
  have hΔ2 : Δ = 2 := by
    have hmod : (∑ d ∈ n.divisors, d) % 3 = 2 := by
      rw [hsig_eq, sigmaPE_two p1, sigmaPE_one p2, sigmaPE_one p3]
      have hSM : SM67 % 3 = 2 := by decide
      have hp1m : (1 + p1 + p1 * p1) % 3 = 1 := by
        have h1 : 1 + p1 + p1 * p1 = 3 * (3 * (p1 / 3) * (p1 / 3) + 5 * (p1 / 3) + 2) + 1 := by
          have : p1 = 3 * (p1 / 3) + 2 := by omega
          nlinarith
        omega
      have hp2m : (p2 + 1) % 3 = 2 := by omega
      have hp3m : (p3 + 1) % 3 = 2 := by omega
      rw [mul4_mod3 hSM hp1m hp2m hp3m]
    rcases hDelta_2_22 with h | h <;> omega
  subst hΔ2
  have hm2_11 := prime_mod11_a1 (p := p2)
    ⟨SM67 * sigmaPE p1 2 * sigmaPE p3 1, by rw [hsig_eq, sigmaPE_one p2]; ring⟩ (hnd11_of_2 rfl)
  have hpr1 : predA2 p1 = true := hnds1
  have hpr2 : predA1D2 p2 = true := by
    simp only [predA1D2, hnds2, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨hm2.2, hm2_11⟩
  have hp2_mem : p2 ∈ c2A1D2 :=
    mem_candsStep6 (by omega) (by omega) (by omega) hpr2
  by_cases hlt1 : p1 < 2261
  · exact checkTuple_sound (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
      hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_211_a
  · by_cases hlt2 : p1 < 2735
    · exact checkTuple_sound (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
        hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_211_b
    · exact checkTuple_sound (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
        hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_211_c

private lemma partB_121
    {p1 p2 p3 Δ n : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1785 ≤ p1) (hp1_hi : p1 ≤ 3199) (hp2_hi : p2 ≤ 5304)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hsig_eq : ∑ d ∈ n.divisors, d = SM67 * sigmaPE p1 1 * sigmaPE p2 2 * sigmaPE p3 1)
    (hsig_eq' : SM67 * sigmaPE p1 1 * sigmaPE p2 2 * sigmaPE p3 1 =
      2 * (M67 * p1 ^ 1 * p2 ^ 2 * p3 ^ 1) + Δ)
    (hn_lt' : M67 * p1 ^ 1 * p2 ^ 2 * p3 ^ 1 < LIMIT)
    (hDelta_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_pos : 0 < Δ)
    (hΔ_lt : Δ < SM67 * sigmaPE p1 1 * sigmaPE p2 2)
    (hdef2 : SM67 * sigmaPE p1 1 * sigmaPE p2 2 < 2 * (M67 * p1 ^ 1 * p2 ^ 2))
    (hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d) (hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d)
    (hnd11_of_2 : Δ = 2 → ¬ 11 ∣ ∑ d ∈ n.divisors, d)
    (hsig_mod3_eq : (∑ d ∈ n.divisors, d) % 3 = Δ % 3)
    (hnds1 : notDivSmall p1 = true) (hnds2 : notDivSmall p2 = true) :
    False := by
  have hm1 := prime_mod_a1 hp1 hodd1 hp1_lo
    ⟨SM67 * sigmaPE p2 2 * sigmaPE p3 1, by rw [hsig_eq, sigmaPE_one p1]; ring⟩ hnd3 hnd5
  have hm2 := prime_mod_a2 hp2 hodd2 (by omega)
    ⟨SM67 * sigmaPE p1 1 * sigmaPE p3 1, by rw [hsig_eq, sigmaPE_two p2]; ring⟩ hnd3
  have hm3 := prime_mod_a1 hp3 hodd3 (by omega)
    ⟨SM67 * sigmaPE p1 1 * sigmaPE p2 2, by rw [hsig_eq, sigmaPE_one p3]; ring⟩ hnd3 hnd5
  have hΔ2 : Δ = 2 := by
    have hmod : (∑ d ∈ n.divisors, d) % 3 = 2 := by
      rw [hsig_eq, sigmaPE_one p1, sigmaPE_two p2, sigmaPE_one p3]
      have hSM : SM67 % 3 = 2 := by decide
      have hp1m : (p1 + 1) % 3 = 2 := by omega
      have hp2m : (1 + p2 + p2 * p2) % 3 = 1 := by
        have h1 : 1 + p2 + p2 * p2 = 3 * (3 * (p2 / 3) * (p2 / 3) + 5 * (p2 / 3) + 2) + 1 := by
          have : p2 = 3 * (p2 / 3) + 2 := by omega
          nlinarith
        omega
      have hp3m : (p3 + 1) % 3 = 2 := by omega
      rw [mul4_mod3 hSM hp1m hp2m hp3m]
    rcases hDelta_2_22 with h | h <;> omega
  subst hΔ2
  have hm1_11 := prime_mod11_a1 (p := p1)
    ⟨SM67 * sigmaPE p2 2 * sigmaPE p3 1, by rw [hsig_eq, sigmaPE_one p1]; ring⟩ (hnd11_of_2 rfl)
  have hpr1 : predA1D2 p1 = true := by
    simp only [predA1D2, hnds1, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨hm1.2, hm1_11⟩
  have hpr2 : predA2 p2 = true := hnds2
  have hp2_mem : p2 ∈ c2A2 :=
    mem_candsStep6 (by omega) (by omega) (by omega) hpr2
  by_cases hlt1 : p1 < 2263
  · exact checkTuple_sound (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
      hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_121_a
  · by_cases hlt2 : p1 < 2737
    · exact checkTuple_sound (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
        (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
        hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_121_b
    · exact checkTuple_sound (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
        (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
        hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_121_c

private lemma partB_112
    {p1 p2 p3 Δ n : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1785 ≤ p1) (hp1_hi : p1 ≤ 3199) (hp2_hi : p2 ≤ 5304)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hsig_eq : ∑ d ∈ n.divisors, d = SM67 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 2)
    (hsig_eq' : SM67 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 2 =
      2 * (M67 * p1 ^ 1 * p2 ^ 1 * p3 ^ 2) + Δ)
    (hn_lt' : M67 * p1 ^ 1 * p2 ^ 1 * p3 ^ 2 < LIMIT)
    (hDelta_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_pos : 0 < Δ)
    (hΔ_lt : Δ < SM67 * sigmaPE p1 1 * sigmaPE p2 1)
    (hdef2 : SM67 * sigmaPE p1 1 * sigmaPE p2 1 < 2 * (M67 * p1 ^ 1 * p2 ^ 1))
    (hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d) (hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d)
    (hnd11_of_2 : Δ = 2 → ¬ 11 ∣ ∑ d ∈ n.divisors, d)
    (hsig_mod3_eq : (∑ d ∈ n.divisors, d) % 3 = Δ % 3)
    (hnds1 : notDivSmall p1 = true) (hnds2 : notDivSmall p2 = true) :
    False := by
  have hm1 := prime_mod_a1 hp1 hodd1 hp1_lo
    ⟨SM67 * sigmaPE p2 1 * sigmaPE p3 2, by rw [hsig_eq, sigmaPE_one p1]; ring⟩ hnd3 hnd5
  have hm2 := prime_mod_a1 hp2 hodd2 (by omega)
    ⟨SM67 * sigmaPE p1 1 * sigmaPE p3 2, by rw [hsig_eq, sigmaPE_one p2]; ring⟩ hnd3 hnd5
  have hm3 := prime_mod_a2 hp3 hodd3 (by omega)
    ⟨SM67 * sigmaPE p1 1 * sigmaPE p2 1, by rw [hsig_eq, sigmaPE_two p3]; ring⟩ hnd3
  have hΔ2 : Δ = 2 := by
    have hmod : (∑ d ∈ n.divisors, d) % 3 = 2 := by
      rw [hsig_eq, sigmaPE_one p1, sigmaPE_one p2, sigmaPE_two p3]
      have hSM : SM67 % 3 = 2 := by decide
      have hp1m : (p1 + 1) % 3 = 2 := by omega
      have hp2m : (p2 + 1) % 3 = 2 := by omega
      have hp3m : (1 + p3 + p3 * p3) % 3 = 1 := by
        have h1 : 1 + p3 + p3 * p3 = 3 * (3 * (p3 / 3) * (p3 / 3) + 5 * (p3 / 3) + 2) + 1 := by
          have : p3 = 3 * (p3 / 3) + 2 := by omega
          nlinarith
        omega
      rw [mul4_mod3 hSM hp1m hp2m hp3m]
    rcases hDelta_2_22 with h | h <;> omega
  subst hΔ2
  have hm1_11 := prime_mod11_a1 (p := p1)
    ⟨SM67 * sigmaPE p2 1 * sigmaPE p3 2, by rw [hsig_eq, sigmaPE_one p1]; ring⟩ (hnd11_of_2 rfl)
  have hm2_11 := prime_mod11_a1 (p := p2)
    ⟨SM67 * sigmaPE p1 1 * sigmaPE p3 2, by rw [hsig_eq, sigmaPE_one p2]; ring⟩ (hnd11_of_2 rfl)
  have hpr1 : predA1D2 p1 = true := by
    simp only [predA1D2, hnds1, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨hm1.2, hm1_11⟩
  have hpr2 : predA1D2 p2 = true := by
    simp only [predA1D2, hnds2, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨hm2.2, hm2_11⟩
  have hp2_mem : p2 ∈ c2A1D2 :=
    mem_candsStep6 (by omega) (by omega) (by omega) hpr2
  by_cases hlt : p1 < 2497
  · exact checkTuple_sound (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
      hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_112_a
  · exact checkTuple_sound (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      (mem_candsStep6 (by omega) (by omega) (by omega) hpr1) hp2_mem
      hp12 hp23 hΔ_pos hΔ_lt hdef2 hsig_eq' hn_lt' shard_112_b

private lemma partB_contra
    {a1 a2 a3 p1 p2 p3 Δ n : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hsum_le : a1 + a2 + a3 ≤ 4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1785 ≤ p1) (hp1_hi : p1 ≤ 3199) (hp2_hi : p2 ≤ 5304)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT)
    (hDelta_eq : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hDelta_2_22 : Δ = 2 ∨ Δ = 22)
    (hdef2 : SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M67 * p1 ^ a1 * p2 ^ a2)) :
    False := by
  have hdvd3_n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨608025 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by norm_num [M67]; ring⟩
  have hdvd5_n : 5 ∣ n := by
    rw [hn_eq]; exact ⟨364815 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by norm_num [M67]; ring⟩
  have hdvd11_n : 11 ∣ n := by
    rw [hn_eq]; exact ⟨165825 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by norm_num [M67]; ring⟩
  have hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d := by
    rcases hdvd3_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_22 with h | h <;> omega
  have hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d := by
    rcases hdvd5_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_22 with h | h <;> omega
  have hnd11_of_2 : Δ = 2 → ¬ 11 ∣ ∑ d ∈ n.divisors, d := by
    intro h2
    rcases hdvd11_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    omega
  have hsig_eq' : SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ := by
    rw [← hsig_eq, ← hn_eq, hDelta_eq]
  have hΔ_pos : 0 < Δ := by rcases hDelta_2_22 with h | h <;> omega
  have hΔ_lt : Δ < SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    have h1 : 1 ≤ sigmaPE p1 a1 := sigmaPE_pos p1 a1
    have h2 : 1 ≤ sigmaPE p2 a2 := sigmaPE_pos p2 a2
    have h3 : SM67 ≤ SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
      calc SM67 = SM67 * 1 * 1 := by ring
        _ ≤ SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left SM67 h1) h2
    have hSM : 22 < SM67 := by norm_num [SM67]
    rcases hDelta_2_22 with h | h <;> omega
  have hn_lt' : M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT := by rw [← hn_eq]; exact hn_lt
  have hnds1 : notDivSmall p1 = true := notDivSmall_of_prime hp1 hp1_lo
  have hnds2 : notDivSmall p2 = true := notDivSmall_of_prime hp2 (by omega)
  have hsig_mod3_eq : (∑ d ∈ n.divisors, d) % 3 = Δ % 3 := by
    rcases hdvd3_n with ⟨q, hq⟩
    omega
  have hcases : (a1 = 1 ∧ a2 = 1 ∧ a3 = 1) ∨ (a1 = 2 ∧ a2 = 1 ∧ a3 = 1) ∨
      (a1 = 1 ∧ a2 = 2 ∧ a3 = 1) ∨ (a1 = 1 ∧ a2 = 1 ∧ a3 = 2) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact partB_111 hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo hp1_hi hp2_hi hp12 hp23
      hsig_eq hsig_eq' hn_lt' hDelta_2_22 hΔ_pos hΔ_lt hdef2 hnd3 hnd5 hsig_mod3_eq hnds1 hnds2
  · exact partB_211 hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo hp1_hi hp2_hi hp12 hp23
      hsig_eq hsig_eq' hn_lt' hDelta_2_22 hΔ_pos hΔ_lt hdef2 hnd3 hnd5 hnd11_of_2 hsig_mod3_eq hnds1 hnds2
  · exact partB_121 hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo hp1_hi hp2_hi hp12 hp23
      hsig_eq hsig_eq' hn_lt' hDelta_2_22 hΔ_pos hΔ_lt hdef2 hnd3 hnd5 hnd11_of_2 hsig_mod3_eq hnds1 hnds2
  · exact partB_112 hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo hp1_hi hp2_hi hp12 hp23
      hsig_eq hsig_eq' hn_lt' hDelta_2_22 hΔ_pos hΔ_lt hdef2 hnd3 hnd5 hnd11_of_2 hsig_mod3_eq hnds1 hnds2

/- ### Part 5: Final assembly -/

private lemma coprime_of_prime_gt {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

private lemma main_contra
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1785 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have h67p : Nat.Prime 67 := by norm_num
  have hnd67 : ¬ 67 ∣ 27225 := by norm_num
  have hcop67 : Nat.Coprime 27225 (67 ^ e67) :=
    (coprime_of_prime_gt h67p hnd67).pow_right e67
  have hnd_p1 : ¬ p1 ∣ 27225 * 67 ^ e67 := by
    intro hd
    rcases hp1.dvd_mul.mp hd with h1 | h2
    · have h1' : p1 ∣ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by simpa [show 27225 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 by norm_num] using h1
      rcases hp1.dvd_mul.mp h1' with h35 | h11
      · rcases hp1.dvd_mul.mp h35 with h3 | h5
        · have := hp1.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp1.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp1.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp1.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop1 : Nat.Coprime (27225 * 67 ^ e67) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 hnd_p1).pow_right a1
  have hnd_p2 : ¬ p2 ∣ 27225 * 67 ^ e67 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · rcases hp2.dvd_mul.mp h1 with h27 | h67
      · have h27' : p2 ∣ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by simpa [show 27225 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 by norm_num] using h27
        rcases hp2.dvd_mul.mp h27' with h35 | h11
        · rcases hp2.dvd_mul.mp h35 with h3 | h5
          · have := hp2.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hp2.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp2.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp2.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop2 : Nat.Coprime (27225 * 67 ^ e67 * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 hnd_p2).pow_right a2
  have hnd_p3 : ¬ p3 ∣ 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · rcases hp3.dvd_mul.mp h1' with h27 | h67
        · have h27' : p3 ∣ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 := by simpa [show 27225 = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 by norm_num] using h27
          rcases hp3.dvd_mul.mp h27' with h35 | h11
          · rcases hp3.dvd_mul.mp h35 with h3 | h5
            · have := hp3.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
            · have := hp3.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hp3.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp3.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop3 : Nat.Coprime (27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 hnd_p3).pow_right a3
  have hsig27225 : ∑ d ∈ (27225 : ℕ).divisors, d = 53599 := by
    rw [show (27225 : ℕ) = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 by norm_num,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2 * 5 ^ 2) (11 ^ 2)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 2) (5 ^ 2)),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2]
    decide
  set A := 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2
  have hsigA : ∑ d ∈ A.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A]
    rw [sum_divisors_mul_coprime hcop2, sum_divisors_mul_coprime hcop1,
      sum_divisors_mul_coprime hcop67, hsig27225,
      sum_divisors_prime_pow_eq_sigmaPE h67p e67,
      sum_divisors_prime_pow_eq_sigmaPE hp1 a1,
      sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3, hsigA,
      sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hA_pos : 0 < A := by
    dsimp only [A]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos hp1.pos)) (Nat.pow_pos hp2.pos)
  have hA_prop : A ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
    rw [hn_eq]
    exact lt_mul_of_one_lt_right hA_pos hp3_gt1
  have hdefA : 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * A := by
    have h1 : ∑ d ∈ A.properDivisors, d < A := hdef A hA_prop
    have h2 : ∑ d ∈ A.properDivisors, d + A = ∑ d ∈ A.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A)).symm
    rw [hsigA] at h2
    omega
  rcases exp_bounds he67 ha1 ha2 ha3 hp1_lo hp12 hp23 hn_eq hn_lt with
    ⟨he67_le, _, _, _, hsum_le⟩
  rcases partA_delta_and_e67 he67 ha1 ha2 ha3 he67_le hsum_le hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_lo hp12 hp23 hn_eq hsig_eq hn_lt hw hdefA with
    ⟨hDelta_2_22, rfl⟩
  have hn_eq' : n = M67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    have hM : 27225 * 67 = M67 := by decide
    rw [hn_eq]
    dsimp only [A]
    rw [pow_one, hM]
  have hsig_eq' : ∑ d ∈ n.divisors, d =
      SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hs67 : sigmaPE 67 1 = 68 := by decide
    have hSM : 53599 * 68 = SM67 := by decide
    rw [hsig_eq, hs67, hSM]
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hw.1
    have h2 : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
    omega
  have hp1_hi : p1 ≤ 3199 := p1_le_3199 hp12 hp23 hn_eq' hsig_eq' hab
  have hp2_hi : p2 ≤ 5304 := p2_le_5304 hp1_lo hp23 hn_eq' hsig_eq' hab
  have hdef2 : SM67 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M67 * p1 ^ a1 * p2 ^ a2) := by
    have hs67 : sigmaPE 67 1 = 68 := by decide
    have hSM : 53599 * 68 = SM67 := by decide
    have hM : 27225 * 67 = M67 := by decide
    rw [hs67, hSM] at hdefA
    dsimp only [A] at hdefA
    rw [pow_one, hM] at hdefA
    exact hdefA
  exact partB_contra ha1 ha2 ha3 hsum_le hp1 hp2 hp3 hodd1 hodd2 hodd3
    hp1_lo hp1_hi hp2_hi hp12 hp23 hn_eq' hsig_eq' hn_lt (by omega) hDelta_2_22 hdef2

end Erdos470Cutoff1785H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p11, e11⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p67, e67⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx11 h3 =>
  cases h3 with | cons hx67 _ =>
  rcases hx3 with ⟨_, rfl, _, h3e⟩; have h3e' : e3 = 2 := (h3e rfl).symm; subst h3e'
  rcases hx5 with ⟨_, rfl, _, h5e⟩; have h5e' : e5 = 2 := (h5e rfl).symm; subst h5e'
  rcases hx11 with ⟨_, rfl, _, h11e⟩; have h11e' : e11 = 2 := (h11e rfl).symm; subst h11e'
  rcases hx67 with ⟨_, rfl, h67e, _⟩
  dsimp only at h67e
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 27225 * 67 ^ e67 * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff1785H2.main_contra h67e ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
    hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
