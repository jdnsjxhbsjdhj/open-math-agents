import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2

/-
Use the cutoffs for p ≥ 15 and for the single-five case with p=13.
Deficiency forces p=13, a=2 and b=1 in the remaining multiple-five
case. The next prime r is at least 387 and three further hypotheses
exclude r = 397, r = 467 and r ≥ 469. Lift a subset-sum interval from
405p. All the small gaps are covered except possibly the excess two.
For that excess, after two further primes the remaining product is
constrained by an inverse congruence. Modulo three and the size bound
force two simple primes, so test whether the discriminant is a square.

Uses the interval and near-perfect search of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FiveValuations

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3
private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

/- ### Verified merged interval-list subset-sum certifier -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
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

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def Cov (N : ℕ) : Prop :=
  ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 216 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, 108 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 108 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 108 ≤ x := by
        have h0 : p * 108 = 108 * p := Nat.mul_comm p 108
        have : p * 108 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 108 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 216) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 216 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private def rootChk (m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 108 && Nat.ble (s - m - 108) iv.2)

private lemma root_ok {m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk m s l = true) : Cov m := by
  simp only [rootChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have hv := validIvs_subsetSumIvs l (nodup_of_nodupBool h1)
  have hsub : l.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp h2 d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1,h.2⟩
  intro t ht hu
  have := propsum hm
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T,hT,he⟩ := hv iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, he⟩

private lemma repeat_three {m : ℕ} (h5 : 5 ∣ m) (h35 : 35 ≤ m) (hnd : ¬ 3 ∣ m)
    (h0 : Cov (m * 3 ^ 4)) :
    ∀ e, 4 ≤ e → Cov (m * 3 ^ e)
  | 0, he => by omega
  | k+1, he => by
    by_cases hk : k+1 = 4
    · rw [hk]; exact h0
    have ih := repeat_three h5 h35 hnd h0 k (by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero _))
    have hmp : 0 < m * 3 ^ k := by positivity
    have hmp' : 0 < m * 3 ^ (k+1) := by positivity
    have hdiv : m * 3 ^ k ∣ m * 3 ^ (k+1) := ⟨3, by rw [pow_succ, mul_assoc]⟩
    have hbig : m * 81 ≤ m * 3 ^ k :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ k))
    have h3 : 3 ∣ m * 3 ^ k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hprop := three_le_prop h3 hmp
    refine cov_lift (by decide) hnd hm 5 ih ?_ ?_ ?_
    · intro c hc
      interval_cases c
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩), by decide⟩
      · exact ⟨{5}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨h5,hm.ne'⟩), by decide⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono hdiv hmp'.ne'), hs⟩
    · have hh := propsum_mono (dvd_mul_right m (3 ^ k)) hmp.ne'
      have := propsum hm
      omega

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 240 ∧ (∑ d ∈ R, d) % p = c

private lemma two_proper {M : ℕ} (h15 : 15 ∣ M) (hM : 0 < M) :
    8 * M ≤ 15 * (∑ d ∈ M.properDivisors, d) := by
  obtain ⟨j,rfl⟩ := h15
  have h3 : 5 * j ∈ (15 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have h5 : 3 * j ∈ (15 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨5, by ring⟩, by omega⟩
  have hs : ({5 * j, 3 * j} : Finset ℕ) ⊆ (15 * j).properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact h3
    · exact h5
  have ht := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hs
  rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton] at ht
  omega

private lemma repeat_prime {m p n : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 18)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h15 : 15 ∣ m * p) (h6 : 4455 ≤ m * p) (hc : Cov (m * p)) :
    ∀ k, 1 ≤ k → Cov (m * p ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hc
  | k + 2, _ => by
    have ih := repeat_prime hp hlo hhi hm hnd hd hres h3 h15 h6 hc (k+1) (by omega)
    have hM : 0 < m * p ^ (k + 1) := by positivity
    have hprop := three_le_prop (dvd_mul_of_dvd_left h3 (p ^ (k + 1))) hM
    have hbig := h6.trans (Nat.mul_le_mul_left m (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
    have hh := two_proper (h15.trans (Nat.mul_dvd_mul_left m (dvd_pow_self p (by omega : k+1 ≠ 0)))) hM
    refine cov_lift hp hnd hm 240 ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hres c hc
      exact ⟨R, fun d hd' => Nat.mem_divisors.mpr ⟨(hR d hd').trans hd,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨p, by rw [pow_succ _ (k+1), mul_assoc]⟩ (by positivity)), hs⟩
    · have hm3 := three_le_prop h3 hm
      have hb := propsum_mono (dvd_mul_right m (p ^ (k+1))) hM.ne'
      have := propsum hm
      by_cases hp10 : p ≤ 10
      · exact le_trans (by omega) (Nat.mul_le_mul_right _ hlo)
      · exact le_trans (by omega) (Nat.mul_le_mul_right _ (by omega : 11 ≤ p))

private def hit (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any (fun iv => Nat.ble iv.1 t && Nat.ble t iv.2)

private lemma hit_ok {l : List ℕ} (hl : nodupBool l = true) {t : ℕ}
    (h : hit (subsetSumIvs l) t = true) : ∃ R ⊆ l.toFinset, ∑ d ∈ R, d = t := by
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  exact validIvs_subsetSumIvs l (nodup_of_nodupBool hl) iv hiv t hc.1 hc.2

private def resChk (p : ℕ) (l : List ℕ) : Bool :=
  let ivs := subsetSumIvs l
  (List.range p).all (fun c => (List.range 3).any (fun j => hit ivs (c + p * j)))

private lemma res_ok {p m : ℕ} (hp : p ≤ 79) (l : List ℕ) (hn : nodupBool l = true)
    (hd : ∀ d ∈ l, d ∣ m) (h : resChk p l = true) : Res p m := by
  intro c hc
  have h0 := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  obtain ⟨j,hj,ht⟩ := List.any_eq_true.mp h0
  obtain ⟨R,hR,hs⟩ := hit_ok hn ht
  refine ⟨R, fun d h => hd d (List.mem_toFinset.mp (hR h)),?_,?_⟩
  · have hj2 : j ≤ 2 := Nat.le_of_lt_succ (List.mem_range.mp hj)
    have hb := Nat.mul_le_mul hp hj2
    omega
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

private def baseL : List ℕ := [405,135,81,45,27,15,9,5,3,1]

private lemma small_six {n t : ℕ} (hd : 405 ∣ n) (hb : 405 < n) (ht : t < 108) (h6 : 6 ∣ t) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have chk : (List.range 18).all (fun j => hit (subsetSumIvs baseL) (6*j)) = true := by decide +kernel
  obtain ⟨j,rfl⟩ := h6
  obtain ⟨T,hT,h⟩ := hit_ok (l := baseL) (by decide) (List.all_eq_true.mp chk j (List.mem_range.mpr (by omega)))
  refine ⟨T, ?_, h⟩
  intro d h'
  have hdiv : ∀ d ∈ baseL, d ∣ 405 := by decide
  have hd' := hdiv d (List.mem_toFinset.mp (hT h'))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd') hb⟩

private lemma approximate (j : ℕ) (h : j ≤ 110) :
    ∃ U ⊆ (405 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 1 := by
  have cert : ∀ i : Fin 111, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 1)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 1)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 405 % d = 0 ∧ d < 405 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 216 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 108 ≤ t) (ht' : t < 108*q + (108 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 108) / q
  have hj : j ≤ 110 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 108 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 108 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 108) q
    have hm := Nat.mod_lt (t - 108) hp.pos
    unfold j
    omega
  have hupper := Nat.mul_le_mul_left q hhi
  rw [Nat.mul_add] at hupper
  obtain ⟨T,hT,hs⟩ := hcov (t - q * ∑ d ∈ U, d) (by omega) (by rw [Nat.mul_succ] at hh; omega)
  have hdis : Disjoint T (U.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro d ht hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact hnd ((dvd_mul_right q x).trans (Nat.mem_properDivisors.mp (hT ht)).1)
  refine ⟨T ∪ U.image (q * ·), ?_, ?_⟩
  · rw [(prop_eq (k := k) hp hnd hM).1]
    exact Finset.union_subset_union (hT.trans Nat.properDivisors_subset_divisors)
      (Finset.image_mono _ (hsub.trans (prop_mono (N := M * q ^ k) ⟨q ^ k, rfl⟩ (Nat.mul_ne_zero hM.ne' (pow_pos hp.pos _).ne'))))
  · rw [Finset.sum_union hdis, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      ← Finset.mul_sum, hs]
    omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hlarge : 4455 ≤ M) (hbig : 2 * q + 216 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (108 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 108 < q * (108 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 108 q
        have := Nat.mod_lt 108 hq.pos
        omega
      have hhi := Nat.mul_div_le 108 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (108 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 405).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 216) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 216 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma root_test {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h79 : p ≤ 79)
    (l : List ℕ) (hr : rootChk (405*p) (726*(1+p)) l = true) (hs : resChk p baseL = true) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have hh : ∑ d ∈ (405*p).divisors, d = 726*(1+p) := by
    rw [show 405*p = 3 ^ 4 * 5 ^ 1 * p ^ 1 by ring,
      sig_mul_pow hp (no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rw [sigmaPE_succ_eq p 0]
    change 726 * (1 + p * 1) = _
    rw [mul_one]
  rw [show 5 * p * 3 ^ 4 = 405*p by ring]
  exact ⟨root_ok (by omega) hh l hr, res_ok h79 baseL (by decide) (by decide) hs⟩

private lemma root_cases {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (h15 : p < 19) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have wh : ∀ i ∈ Finset.Ico 11 19, Nat.Prime i → i = 11 ∨ i = 13 ∨ i = 17 := by decide
  have h7 : 7 ≤ p := by omega
  have h79 : p ≤ 18 := by omega
  rcases wh p (Finset.mem_Ico.mpr ⟨h11,h15⟩) hp with rfl|rfl|rfl
  · exact root_test hp h7 (by omega) [1485, 891, 495, 405, 297, 165, 135, 99, 81, 55, 45, 33, 27, 15, 11, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 (by omega) [1755, 1053, 585, 405, 351, 195, 135, 117, 81, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 (by omega) [2295, 1377, 765, 459, 405, 255, 153, 135, 85, 81, 51, 45, 27, 17, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
private lemma initial {e a p b : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h15 : p < 19)
    (he : 4 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Cov (3 ^ e * 5 ^ a * p ^ b) ∧ 4455 ≤ 3 ^ e * 5 ^ a * p ^ b ∧ 405 ∣ 3 ^ e * 5 ^ a * p ^ b := by
  have h79 : p ≤ 18 := by omega
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have n3p : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq h3 hp).mp h)
  have n5p : ¬ 5 ∣ p := fun h => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h)
  have hp0 := hp.pos
  have he0 : 81 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he
  have ha0 := pow_ge_self (q := 5) (by decide) ha
  have hb0 := pow_ge_self hp.pos hb
  have h81 : 81 ∣ 3 ^ e := pow_dvd_pow 3 (by omega : 4 ≤ e)
  have h405 : 405 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul h81 (dvd_pow_self 5 (by omega : a ≠ 0))
  obtain ⟨hraw,hres⟩ := root_cases hp h7 h15
  have c3 := repeat_three (dvd_mul_right 5 p) (by omega) (no_prod h3 (by decide) n3p) hraw e (by omega)
  rw [show 5 * p * 3 ^ e = 3 ^ e * p * 5 by ring] at c3
  have rp : Res 5 81 := res_ok (by decide) [81,27,9,3,1] (by decide) (by decide) (by decide +kernel)
  have c5 := repeat_prime h5 le_rfl (by decide) (by positivity) (no_prod h5 (not_dvd_pow h5 h3 (by decide)) n5p)
    (dvd_mul_of_dvd_left h81 p) rp (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : e ≠ 0)) p)
    (by rw [mul_right_comm]; exact dvd_mul_of_dvd_left ((by decide : 15 ∣ 405).trans (Nat.mul_dvd_mul h81 dvd_rfl)) p)
    (by have := Nat.mul_le_mul he0 h7; omega) c3 a ha
  rw [show 3 ^ e * p * 5 ^ a = 3 ^ e * 5 ^ a * p by ring] at c5
  have hm := Nat.mul_le_mul he0 ha0
  have hm' := Nat.mul_le_mul hm h7
  exact ⟨repeat_prime hp (by omega) h79 (by positivity) (no_prod hp (not_dvd_pow hp h3 (by omega))
    (not_dvd_pow hp h5 (by omega))) h405 hres ((by decide : 3 ∣ 405).trans h405) (dvd_mul_of_dvd_left ((by decide : 15 ∣ 405).trans h405) _) (by omega) c5 b hb,
    le_trans (by omega) (Nat.mul_le_mul_left _ hb0), dvd_mul_of_dvd_left h405 _⟩

private lemma large_prop {M : ℕ} (hd : 135 ∣ M) (hp : 0 < M) :
    7 * M ≤ 9 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsum : ∑ d ∈ (135 : ℕ).divisors, d = 240 := by
    rw [show 135 = 3 ^ 3 * 5 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  have h := propsum (by decide : 0 < 135)
  rw [hsum] at h
  have hs : ∑ d ∈ (135 : ℕ).properDivisors, d = 105 := Nat.add_right_cancel
    (show (∑ d ∈ (135 : ℕ).properDivisors, d) + 135 = 105 + 135 from h)
  have hsub : (135 : ℕ).properDivisors.image (· * a) ⊆ (135*a).properDivisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have hh := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hh.1 (dvd_refl a), Nat.mul_lt_mul_of_pos_right hh.2 ha⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_image (fun d _ e _ h => Nat.eq_of_mul_eq_mul_right ha h), ← Finset.sum_mul, hs] at hle
  omega

private lemma advance {M q a : ℕ} (hM : Cov M) (hm : 4455 ≤ M) (hd : 405 ∣ M)
    (hq : q.Prime) (h9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hbound : 18 * q + 1944 ≤ 7 * M) : Cov (M * q ^ a) := by
  have pos : 0 < M := by omega
  have hs := large_prop ((by decide : 135 ∣ 405).trans hd) pos
  exact cov_qlift hq h9 hnd hd pos hM hm (by omega) a

private lemma last_prime {M q a : ℕ} (hm : 10000 ≤ M) (hd : 405 ∣ M) (hq : q.Prime)
    (hnd : ¬ q ∣ M) (hq9 : 9 ≤ q) (h6 : 6 ∣ ∑ d ∈ M.divisors, d) (hdef : M.Deficient)
    (hab : (M * q ^ a).Abundant) : 2 * q + 216 ≤ ∑ d ∈ M.properDivisors, d := by
  let S := ∑ d ∈ M.divisors, d
  have hsum := propsum (by omega : 0 < M)
  unfold Nat.Deficient at hdef
  have hgap : S + 6 ≤ 2 * M := by
    have h3 : 3 ∣ M := (by decide : 3 ∣ 405).trans hd
    have h6' : 6 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h3
    unfold S
    omega
  have pos : 0 < q ^ a := pow_pos hq.pos _
  have hsum' := propsum (Nat.mul_pos (by omega : 0 < M) pos)
  rw [sig_mul_pow hq hnd] at hsum'
  unfold Nat.Abundant at hab
  have hab' : 2 * M * q ^ a < S * sigmaPE q a := by
    unfold S
    rw [mul_assoc]
    omega
  have hs : 2 * M * (q - 1) < S * q := by
    exact Nat.lt_of_mul_lt_mul_right (calc 2 * M * (q - 1) * q ^ a = 2 * M * q ^ a * (q - 1) := by ring
      _ < S * sigmaPE q a * (q - 1) := Nat.mul_lt_mul_of_pos_right hab' (by have := hq.two_le; omega)
      _ = S * (sigmaPE q a * (q - 1)) := by ring
      _ ≤ S * (q * q ^ a) := Nat.mul_le_mul_left _ (sigmaPE_mul_sub_lt hq.pos a).le
      _ = S * q * q ^ a := by ring)
  have hu := Nat.mul_le_mul_right q hgap
  rw [Nat.add_mul] at hu
  rw [Nat.mul_sub, Nat.mul_one] at hs
  have hu' : 7 * M < 4 * S := by
    by_contra! hsmall
    have ha' := Nat.mul_le_mul_right q hsmall
    have hq' := Nat.mul_le_mul_left M hq9
    rw [Nat.mul_assoc, Nat.mul_assoc] at ha'
    rw [Nat.mul_assoc] at hs
    omega
  change (∑ d ∈ M.properDivisors, d) + M = S at hsum
  omega

private lemma sig_all { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z) :
    ∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d =
      sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  exact s6

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma small_even {p n t : ℕ} (hp : p = 13)
    (hd : 2025 * p ∣ n) (hb : 2025 * p < n) (ht : t < 108) (h2 : 2 ∣ t) (ht2 : t ≠ 2) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  let L := [81,75,45,27,25,15,9,5,3,1,p]
  subst p
  have hdiv : ∀ d ∈ L, d ∣ 2025 * 13 := by unfold L ; decide
  have nd : nodupBool L = true := by unfold L ; decide
  have chk : ∀ j ∈ Finset.range 54, 2*j ≠ 2 → hit (subsetSumIvs L) (2*j) = true := by
    unfold L ; decide +kernel
  obtain ⟨j,rfl⟩ := h2
  obtain ⟨T,hT,h'⟩ := hit_ok (l := L) nd (chk j (Finset.mem_range.mpr (by omega)) ht2)
  refine ⟨T, ?_, h'⟩
  intro d h''
  have hd' := hdiv d (List.mem_toFinset.mp (hT h''))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd') hb⟩


private def Tail (M q k : ℕ) : Prop :=
  2 * M * (q - k) < (∑ d ∈ M.divisors, d) * q

private lemma peel {M p a q k : ℕ} (hp : p.Prime) (hn : ¬ p ∣ M) (hq : 9 ≤ q) (hl : q ≤ p)
    (hk : k ≤ 3) (h : Tail (M * p ^ a) q k) : Tail M q (k+1) := by
  unfold Tail at *
  rw [sig_mul_pow hp hn] at h
  have h0 : (q - (k+1)) * q ≤ (q-k) * (q-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  have h1 := sigmaPE_mul_sub_lt_of_le (by omega : 2 ≤ q) hl a
  exact Nat.lt_of_mul_lt_mul_right (calc
    2 * M * (q - (k+1)) * (p ^ a * q) = 2 * (M * p ^ a) * ((q - (k+1)) * q) := by ring
    _ ≤ 2 * (M * p ^ a) * ((q-k) * (q-1)) := Nat.mul_le_mul_left _ h0
    _ = 2 * (M * p ^ a) * (q-k) * (q-1) := by ring
    _ < ((∑ d ∈ M.divisors, d) * sigmaPE p a * q) * (q-1) := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ = ((∑ d ∈ M.divisors, d) * q) * (sigmaPE p a * (q-1)) := by ring
    _ ≤ ((∑ d ∈ M.divisors, d) * q) * (p ^ a * q) := Nat.mul_le_mul_left _ h1.le)

private lemma close_tail {N : ℕ} (hp : 0 < N) (ha : N.Abundant) {q : ℕ} (hq : 9 ≤ q) : Tail N q 0 := by
  have hs := propsum hp
  unfold Nat.Abundant at ha
  exact Nat.mul_lt_mul_of_pos_right (by omega : 2 * N < ∑ d ∈ N.divisors, d) (by omega)

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (81 * u) + D ∧ 81 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (81 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (81 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (81 * (u * T)) + D ∧ 81 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (81 * (u * q ^ e * T)) + D := hW
        _ = 2 * (81 * (u * (q ^ e * T))) + D := by ring
    · calc 81 * (u * (q ^ e * T)) = 81 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
    · exact Nat.mul_pos (pow_pos hq.pos e) hT
    · intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact le_trans hqe (Nat.le_mul_of_pos_right _ hT)

private lemma sol_lo {D u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ((q, e) :: ys)) (hl : lo' ≤ q) : Sol D u s lo' ((q, e) :: ys) :=
  ⟨hl, h.2⟩

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  omega

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (81 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 81 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (81 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (81 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (81 * u) * (q - 1) ^ ys.length)
          = 2 * (81 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 81 * u * q ^ ys.length ≤ 81 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 81 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (81 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (81 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (81 * (u * T)) := by
    rw [show 2 * (81 * (u * T)) = 2 * (81 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (81 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

-- At a deficient prefix m, the remaining product T satisfies s | 2(mT+1).
-- A negative inverse x of m modulo s pins down 2T modulo s. We check
-- the inverse identity explicitly before discarding a branch.
private def negInv : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | _ + 1, 1, b => b - 1
  | f + 1, a + 2, b => b - (b * negInv f (b % (a + 2)) (a + 2) + 1) / (a + 2)

private def resB (m s : ℕ) : Bool :=
  let x := negInv 64 (m % s) s
  if Nat.beq ((m*x+1) % s) 0 then Nat.blt (m * ((2*x) % s)) (2 * NB) else true

private lemma resB_of {m s W T : ℕ} (he : s * W = 2 * (m * T) + 2)
    (hb : m * T < NB) : resB m s = true := by
  unfold resB
  let x := negInv 64 (m % s) s
  change (if Nat.beq ((m*x+1) % s) 0 then Nat.blt (m * ((2*x) % s)) (2 * NB) else true) = true
  split
  · rename_i h
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
    have hl : 2*x + s * (2*T*a) = 2*T + s * (x*W) := by
      calc 2*x + s * (2*T*a) = 2*x + 2*T*(s*a) := by ring
           _ = 2*T + x*(s*W) := by rw [he,← ha]; ring
           _ = _ := by ring
    have hh := congrArg (fun t => t % s) hl
    simp only [Nat.add_mul_mod_self_left] at hh
    rw [Nat.blt_eq,hh]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.mod_le _ _))
      (by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hb (by decide))
  · rfl

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (81 * u))) 0) && Nat.blt s (2 * (81 * u)) && resB (81 * u) s

-- If the remaining exponents are all one, reduction mod 3 forces
-- every remaining prime to be 1 mod 3, since the target excess is two.
private lemma sol_extra (q : ℕ) (hq : 11 ≤ q) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), q ≤ lo →
    Sol 2 u s lo ys → (s * 2 ^ ys.length) % 3 = 2 ∨ 81 * u * q ^ (ys.length + 1) < NB
  | [], _, _, _, _, h => by
    left
    rw [List.length_nil, pow_zero, mul_one, h.1]
    omega
  | (p,e) :: ys, u, s, lo, hqlo, h => by
    obtain ⟨hlo,hp,he,_,ht⟩ := h
    have hqp : q ≤ p := le_trans hqlo hlo
    rw [List.length_cons]
    by_cases he1 : e = 1
    · subst e
      rcases sol_extra q hq ys _ _ _ (by omega) ht with heq|hlt
      · left
        rw [show sigmaPE p 1 = 1 + p by simp [sigmaPE],mul_right_comm] at heq
        have hne : p % 3 ≠ 0 := by
          intro h0
          exact (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0))
        have hr : p % 3 = 1 := by
          by_contra! h1
          have hb : (1 + p) % 3 = 0 := by omega
          rw [Nat.mul_mod, hb, mul_zero] at heq
          contradiction
        rw [pow_succ, ← mul_assoc, Nat.mul_mod]
        rw [Nat.mul_mod, show (1+p) % 3 = 2 by omega] at heq
        exact heq
      · right
        rw [pow_one] at hlt
        calc 81 * u * q ^ (ys.length + 1 + 1) = 81 * (u * q) * q ^ (ys.length + 1) := by ring
          _ ≤ 81 * (u * p) * q ^ (ys.length + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqp))
          _ < NB := hlt
    · right
      obtain ⟨W,T,_,hsz,hpow,_,_,_⟩ := sol_total 2 ys _ _ _ ht
      have hp2 : q ^ 2 ≤ p ^ e := (Nat.pow_le_pow_left hqp 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
      have hT : q ^ ys.length ≤ T := (Nat.pow_le_pow_left (by omega : q ≤ p + 2) _).trans hpow
      calc 81 * u * q ^ (ys.length + 1 + 1) = 81 * (u * q ^ 2 * q ^ ys.length) := by ring
        _ ≤ 81 * (u * p ^ e * T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) hT)
        _ < NB := hsz

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (81 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (81 * u * q ^ k) NB &&
    (Nat.beq ((s * 2 ^ k) % 3) 2 || Nat.blt (81 * u * q ^ (k+1)) NB)

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (81 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (81 * u)) ∣ D)
    (hlt : s < 2 * (81 * u)) {lo : ℕ} {ys : List (ℕ × ℕ)}
    (hsol : Sol D u s lo ys) : okB u s = true := by
  obtain ⟨W,T,hW,hb,_⟩ := sol_total D ys _ _ _ hsol
  have h2 : D = 2 := by simpa [Ds] using hD
  rw [h2,← mul_assoc 81] at hW
  rw [← mul_assoc] at hb
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩,resB_of hW hb⟩

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 7 → q % p ≠ 0 := by
    intro p hp hp7 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7]; rfl

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hu : 0 < u)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (81 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (81 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef hsol
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 81 * (u * q ^ j * T) := by
          have hp : 0 < 81 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 81 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 81 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 81 * u * q ^ j * q ^ k' ≤ 81 * (u * q ^ e * T) := by
        calc 81 * u * q ^ j * q ^ k' ≤ 81 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 81 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 11 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 11 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h11, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB (k' + 1) u s q) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h11)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h11) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := Ds_pos hD
      obtain ⟨c1, c2⟩ := sol_cond (lo := q) (q := q) hD0 (by omega) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      have hqh : q < hi := lt_of_le_of_lt hsol.1 hhd'
      have hD2 : D = 2 := by simpa [Ds] using hD
      subst D
      have hx := sol_extra q h11 _ _ _ _ le_rfl hsol
      rw [hlen] at hx
      simp only [condB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]
      exact ⟨hqh, ⟨c1, c2⟩, hx⟩

-- For two final primes x,y and T=x*y, W=(x+1)*(y+1) we have
-- (W-T-1)^2 - 4*T = (y-x)^2. At most two candidates for 2*T fit.
private def discrB (m s t : ℕ) : Bool :=
  let T := t / 2
  let W := (2 * (m * T) + 2) / s
  let d := (W - T - 1)^2 - 4*T
  !(Nat.blt (m * T) NB) || Nat.blt ((W - T - 1)^2) (4*T) || !(Nat.beq (Nat.sqrt d ^ 2) d)

private def pairB (m s lo : ℕ) : Bool :=
  let a := negInv 64 (m % s) s
  let t := (2*a) % s
  Nat.beq (s % 3) 2 && Nat.ble NB (m * lo^4) && Nat.ble NB (m*s) &&
    Nat.beq ((m*a+1) % s) 0 && discrB m s t && discrB m s (t+s)

private lemma discr_not {m s x y : ℕ} (hs : 0 < s) (hxy : x ≤ y)
    (he : s * ((1+x)*(1+y)) = 2 * (m * (x*y)) + 2) (hb : m * (x*y) < NB) :
    discrB m s (2 * (x*y)) ≠ true := by
  have h1 : (1+x)*(1+y) = x*y + 1 + (x+y) := by ring
  have h2 : (x+y)^2 = 4*(x*y) + (y-x)^2 := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [Nat.add_sub_cancel_left]
    ring
  have h3 : (1+x)*(1+y) - x*y - 1 = x+y := by omega
  simp only [discrB, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← he,
    Nat.mul_div_cancel_left _ hs,h3,h2]
  simp [hb, Nat.not_lt_of_ge (Nat.le_add_right _ _)]

private lemma mod_two_one (x y : ℕ) (hy : y % 3 ≠ 0) :
    (2 * ((1+x+x^2) % 3) % 3 * ((1+y) % 3)) % 3 ≠ 2 := by
  have hx := Nat.mod_lt x (by decide : 0 < 3)
  have hy' := Nat.mod_lt y (by decide : 0 < 3)
  rw [Nat.add_mod (1+x), Nat.pow_mod, Nat.add_mod 1 x, Nat.add_mod 1 y]
  interval_cases x % 3 <;> interval_cases y % 3 <;> first | contradiction | decide

private lemma pair_sound {u s lo hi : ℕ} (h11 : 11 ≤ lo) (h : pairB (81*u) s lo = true) :
    Good 2 u s lo hi := by
  intro hu _ D hD ys hlen _ hsol
  have hD2 : D = 2 := by simpa [Ds] using hD
  subst D
  match ys with
  | [(x,e),(y,f)] =>
    obtain ⟨hx,hxp,he,_,hy,hyp,hf,_,heq,hsize⟩ := hsol
    let m := 81*u
    let a := negInv 64 (m % s) s
    let t := (2*a) % s
    simp only [pairB,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨hs3,h4⟩,hms⟩,hinv⟩,hd1⟩,hd2⟩ := h
    have hs : 0 < s := by omega
    have hef : e + f ≤ 3 := by
      by_contra! ha
      have hl : lo ^ 4 ≤ lo ^ (e+f) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_add] at hl
      have hb := hl.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left (by omega : lo ≤ y) _))
      have hc := Nat.mul_le_mul_left (81*u) hb
      rw [← mul_assoc, ← mul_assoc] at hsize
      rw [← mul_assoc] at hc
      exact (Nat.not_lt.mpr (by simpa using h4)) (hc.trans_lt hsize)
    have hx3 : x % 3 ≠ 0 := fun h => (by omega : 3 ≠ x)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hxp).mp (Nat.dvd_of_mod_eq_zero h))
    have hy3 : y % 3 ≠ 0 := fun h => (by omega : 3 ≠ y)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hyp).mp (Nat.dvd_of_mod_eq_zero h))
    have hm3 : s * sigmaPE x e * sigmaPE y f % 3 = 2 := by omega
    have hboth : e=1 ∧ f=1 := by
      rcases (show e=1 ∧ f=1 ∨ e=2 ∧ f=1 ∨ e=1 ∧ f=2 by omega) with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · rw [Nat.mul_mod, Nat.mul_mod s, hs3] at hm3
        exact False.elim (mod_two_one x y hy3 (by simpa [sigmaPE] using hm3))
      · rw [mul_right_comm, Nat.mul_mod, Nat.mul_mod s, hs3] at hm3
        exact False.elim (mod_two_one y x hx3 (by simpa [sigmaPE] using hm3))
    obtain ⟨rfl,rfl⟩ := hboth
    let W := (1+x)*(1+y)
    let T := x*y
    have hw : s * W = 2*(m*T)+2 := by simpa [sigmaPE,W,T,m,mul_assoc] using heq
    have ht : m*T < NB := by simpa [m,T,mul_assoc] using hsize
    have ht2 : 2*T < 2*s := by
      have hc : T < s := Nat.lt_of_mul_lt_mul_left (ht.trans_le (by simpa [m] using hms))
      omega
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero (show (m*a+1) % s = 0 from hinv)
    have hr : 2*a + s*(2*T*v) = 2*T + s*(a*W) := by
      calc 2*a + s*(2*T*v) = 2*a + 2*T*(s*v) := by ring
           _ = 2*T + a*(s*W) := by rw [hw,← hv];ring
           _ = _ := by ring
    have htres := congrArg (fun x => x % s) hr
    simp only [Nat.add_mul_mod_self_left] at htres
    have htval : 2*T = t ∨ 2*T = t+s := by
      change t = 2*T % s at htres
      by_cases hh : 2*T < s
      · left; rwa [Nat.mod_eq_of_lt hh,eq_comm] at htres
      · rw [Nat.mod_eq_sub_mod (by omega : s ≤ 2*T), Nat.mod_eq_of_lt (by omega)] at htres
        omega
    apply discr_not hs (show x ≤ y by omega) hw ht
    change discrB m s (2*T) = true
    rcases htval with hv|hv
    · rw [hv]; exact hd1
    · rw [hv]; exact hd2
  | [] | [_] | _::_::_::_ => simp at hlen

private def thirdB (u s lo hi : ℕ) : Bool :=
  qLoop 3 u s hi (fun u' s' lo' => pairB (81*u') s' lo') 1000000000 lo

private theorem third_sound {u s lo hi : ℕ} (ho : lo % 2 = 1) (h11 : 11 ≤ lo) (ht : thirdB u s lo hi = true) :
    Good 3 u s lo hi := by
  intro hu _ D hD ys hlen hhd hsol
  refine qLoop_sound (k' := 2) (by decide) hu ?_ 1000000000 lo ho h11 ht D hD ys hlen hhd hsol
  intro q u' s' _ hq h
  exact pair_sound (by omega) h

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good k u s lo h) (h2 : Good k u s h hi) :
    Good k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))

private def fourthB (lo hi : ℕ) : Bool :=
  qLoop 4 325 52514 hi (fun u s lo' => thirdB u s lo' NB) 1000000000 lo

private theorem fourth_sound (lo hi : ℕ) (ho : lo % 2 = 1) (h11 : 11 ≤ lo) (ht : fourthB lo hi = true) :
    Good 4 325 52514 lo hi := by
  intro hu _ D hD ys hlen hhd hsol
  refine qLoop_sound (k' := 3) (by decide) hu ?_ 1000000000 lo ho h11 ht D hD ys hlen hhd hsol
  intro q u' s' hq hq11 h
  exact third_sound (by omega) (by omega) h

private theorem first54 : Good 4 325 52514 387 391 :=
  fourth_sound 387 391 rfl (by decide) (by decide +kernel)
private theorem at_399 : Good 4 325 52514 399 421 :=
  fourth_sound 399 421 rfl (by decide) (by decide +kernel)
private theorem at_421 : Good 4 325 52514 421 423 :=
  fourth_sound 421 423 rfl (by decide) (by decide +kernel)
private theorem at_423 : Good 4 325 52514 423 433 :=
  fourth_sound 423 433 rfl (by decide) (by decide +kernel)
private theorem at_433 : Good 4 325 52514 433 435 :=
  fourth_sound 433 435 rfl (by decide) (by decide +kernel)
private theorem at_435 : Good 4 325 52514 435 457 :=
  fourth_sound 435 457 rfl (by decide) (by decide +kernel)
private theorem at_457 : Good 4 325 52514 457 459 :=
  fourth_sound 457 459 rfl (by decide) (by decide +kernel)
private theorem at_459 : Good 4 325 52514 459 463 :=
  fourth_sound 459 463 rfl (by decide) (by decide +kernel)
private theorem at_463 : Good 4 325 52514 463 465 :=
  fourth_sound 463 465 rfl (by decide) (by decide +kernel)
private theorem at_465 : Good 4 325 52514 465 467 :=
  fourth_sound 465 467 rfl (by decide) (by decide +kernel)
private theorem high54 : Good 4 325 52514 399 467 := (good_split at_399 (good_split at_421 (good_split at_423 (good_split at_433 (good_split at_435 (good_split at_457 (good_split at_459 (good_split at_463 at_465))))))))

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

set_option maxHeartbeats 1500000 in
private lemma exclude { e a p b r c x i y j z k t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp11 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 4) (ha : a = 2) (hb : b = 1) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < 10^21) (hp13 : p = 13) (hcut : 387 ≤ r ∧ r < 391 ∨ 399 ≤ r ∧ r < 467)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hgap : (∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) + t)
    (hD : t ∈ Ds) : False := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  have p0 := hp.pos; have r0 := hr.pos; have x0 := hx.pos; have y0 := hy.pos; have z0 := hz.pos
  have hrc := pow_ge_self hr.pos hc
  have hxi := pow_ge_self hx.pos hi
  have hyj := pow_ge_self hy.pos hj
  have hzk := pow_ge_self hz.pos hk
  have heq : 81 * (5 ^ a * p ^ b) = 3^e * 5^a * p^b := by rw [he, mul_assoc]; rfl
  obtain ⟨lo,hi',hl,hh,hg⟩ : ∃ lo hi', lo ≤ r ∧ r < hi' ∧
      Good 4 (5^a*p^b) (sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b) lo hi' := by
    rw [hp13,he,ha,hb]
    rcases hcut with ⟨hl,hh⟩|⟨hl,hh⟩
    · exact ⟨387,391,hl,hh,first54⟩
    · exact ⟨399,467,hl,hh,high54⟩
  have m1 : 3 ^ e * 5 ^ a * p ^ b ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * (r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ r ^ c) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)))
  have hd1 := def_sig (by positivity) (hdef _ m1)
  rw [s2] at hd1
  have m2 : 3 ^ e * 5 ^ a * p ^ b * r ^ c ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * (x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ x ^ i) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))
  have hd2 := def_sig (by positivity) (hdef _ m2)
  rw [s3] at hd2
  have m3 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * (y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ y ^ j) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)
  have hd3 := def_sig (by positivity) (hdef _ m3)
  rw [s4] at hd3
  have m4 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * (z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    omega
  have hd4 := def_sig (by positivity) (hdef _ m4)
  rw [s5] at hd4
  rw [s6] at hgap
  refine hg (by positivity) (by rw [heq]; exact hd1) t hD [(r,c),(x,i),(y,j),(z,k)] rfl ?_
    ⟨hl,hr,hc,fun _ => ?_,hrx,hx,hi,fun _ => ?_,hxy,hy,hj,
      fun _ => ?_,hyz,hz,hk,fun h => absurd rfl h,?_,?_⟩
  · intro w hw
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw
    exact hh
  · rw [← heq] at hd2
    simpa only [mul_assoc] using hd2
  · rw [← heq] at hd3
    simpa only [mul_assoc] using hd3
  · rw [← heq] at hd4
    simpa only [mul_assoc] using hd4
  · rw [← heq] at hgap
    simpa only [mul_assoc] using hgap
  · rw [← heq] at hn
    simpa only [NB, mul_assoc] using hn


private lemma bounds {n p r x : ℕ} (hp : p.Prime) (hr : r.Prime) (hx : x.Prime)
    (h11 : 11 ≤ p) (h19 : p < 15) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x)
    (hd : 405 * p * r * x ∣ n) (hlt : 405 * p * r * x < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : (p = 11 → 47 ≤ r ∧ 20000000 ≤ 405 * p * r * x) ∧ (p = 13 → 29 ≤ r) := by
  have wh : p = 11 ∨ p = 13 :=
    (by decide : ∀ i ∈ Finset.Ico 11 15, Nat.Prime i → i = 11 ∨ i = 13) p
      (Finset.mem_Ico.mpr ⟨h11,h19⟩) hp
  have hp0 := hp.pos; have hr0 := hr.pos; have hx0 := hx.pos
  have sp : (∑ d ∈ (405*p).divisors, d) = 726 * (p+1) := by
    rw [show 405*p = 3^4 * 5^1 * p^1 by ring,
      sig_mul_pow hp (by rcases wh with rfl|rfl <;> decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sigmaPE_succ_eq p 0]
    change 726 * (1 + p*1) = _
    rw [mul_one,add_comm]
  have sr : (∑ d ∈ (405*p*r).divisors, d) = 726 * (p+1) * (r+1) := by
    have hn : ¬ r ∣ 405 * p := no_prod hr (by
      rw [show 405 = 3^4 * 5^1 by decide]
      exact no_prod hr (not_dvd_pow hr (by decide) (by omega)) (not_dvd_pow hr (by decide) (by omega)))
      (fun d => (by omega : r ≠ p) ((Nat.prime_dvd_prime_iff_eq hr hp).mp d))
    rw [show 405*p*r = 405*p*r^1 by ring, sig_mul_pow hr hn, sp, sigmaPE_succ_eq r 0]
    change _ * (1 + r*1) = _
    rw [mul_one,add_comm 1]
  have sx : (∑ d ∈ (405*p*r*x).divisors, d) = 726 * (p+1) * (r+1) * (x+1) := by
    have hn : ¬ x ∣ 405 * p * r := no_prod hx (no_prod hx (by
      rw [show 405 = 3^4 * 5^1 by decide]
      exact no_prod hx (not_dvd_pow hx (by decide) (by omega)) (not_dvd_pow hx (by decide) (by omega)))
      (fun d => (by omega : x ≠ p) ((Nat.prime_dvd_prime_iff_eq hx hp).mp d)))
      (fun d => (by omega : x ≠ r) ((Nat.prime_dvd_prime_iff_eq hx hr).mp d))
    rw [show 405*p*r*x = 405*p*r*x^1 by ring, sig_mul_pow hx hn, sr, sigmaPE_succ_eq x 0]
    change _ * (1 + x*1) = _
    rw [mul_one,add_comm 1]
  have hj : 405*p*r ≤ 405*p*r*x := Nat.le_mul_of_pos_right _ hx0
  have br := def_sig (by positivity : 0 < 405*p*r) (hdef _ (Nat.mem_properDivisors.mpr
    ⟨(dvd_mul_right _ x).trans hd, lt_of_le_of_lt hj hlt⟩))
  have bx := def_sig (by positivity : 0 < 405*p*r*x) (hdef _ (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩))
  rw [sr] at br
  rw [sx] at bx
  constructor
  · intro h11p
    subst p
    have h47 : 47 ≤ r := prime_gap hr (a := 45) (by omega) (by decide)
    refine ⟨h47, ?_⟩
    by_cases h67 : 67 ≤ r
    · exact le_trans (by decide : 20000000 ≤ 405*11*67*69)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h67) (by omega))
    have h97 : 97 ≤ x := by
      by_contra! hn
      have hr' := Nat.mul_le_mul_left r (show x ≤ 96 by omega)
      have hx' := Nat.mul_le_mul_right x (show r ≤ 66 by omega)
      nlinarith only [bx,hr',hx',hn,h47,h67]
    exact le_trans (by decide : 20000000 ≤ 405*11*47*97) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h47) h97)
  · intro h13p
    subst p
    exact prime_gap hr (a := 28) (by omega) (by decide)

private lemma prefix_def {n p a b : ℕ} (hp : p.Prime) (h11 : 11 ≤ p)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : 81 * 5^a * p^b ∣ n) (hlt : 81 * 5^a * p^b < n) :
    121 * sigmaPE 5 a * sigmaPE p b < 2*(81 * 5^a * p^b) := by
  have h5 : Nat.Prime 5 := by decide
  have hh := def_sig (by have := hp.pos; positivity : 0 < 81 * 5^a * p^b) (hdef _ (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩))
  rw [show 81 = 3^4 by decide, sig_mul_pow hp (no_prod hp (not_dvd_pow hp Nat.prime_three (by omega))
      (not_dvd_pow hp h5 (by omega))),sig_mul_pow h5 (by decide),
      sum_divisors_prime_pow_eq_sigmaPE Nat.prime_three] at hh
  exact hh

set_option maxHeartbeats 3000000 in
private lemma close { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 4) (h25 : p < 15) (hone : p = 13 → a = 1 → r < 29)
    (hcut : p = 13 → a = 2 → b = 1 → r < 469 ∧ r ≠ 397 ∧ r ≠ 467)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have x17 : 17 ≤ x := prime_gap hx (a := 15) (by omega) (by decide)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ e * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change D * z ^ k < 10^21 at hn
  obtain ⟨cA,mA,dA⟩ := initial hp hp1 (by omega) (by omega : 4 ≤ e) ha hb
  change 4455 ≤ A at mA
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have gB : A < B := lt_of_lt_of_le (show A < A * r by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) (by omega : 0 < A)) lb
  have gC : B < C := lt_of_lt_of_le (show B < B * x by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < x) (by omega : 0 < B)) lc
  have gD : C < D := lt_of_lt_of_le (show C < C * y by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < y) (by omega : 0 < C)) ld
  have gN : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
  change (∀ d ∈ N.properDivisors, d.Deficient) at hdef
  have dd : D ∣ N := dvd_mul_right _ _
  have dc : C ∣ N := (dvd_mul_right C _).trans dd
  have db : B ∣ N := (dvd_mul_right B _).trans dc
  have da : A ∣ N := (dvd_mul_right A _).trans db
  have dB : 405 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 405 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 405 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 405 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have hn' : D * z < 10 ^ 21 := lt_of_le_of_lt ln hn
  have h0 : 405 * p ∣ A := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (by rw [he] : 3^4 ∣ 3^e) (dvd_pow_self 5 (by omega : a ≠ 0))) (dvd_pow_self p (by omega : b ≠ 0))
  have h1 : 405*p*r ∣ B := Nat.mul_dvd_mul h0 (dvd_pow_self r (by omega : c ≠ 0))
  have h2 : 405*p*r*x ∣ C := Nat.mul_dvd_mul h1 (dvd_pow_self x (by omega : i ≠ 0))
  obtain ⟨h11p,h13p⟩ := bounds hp hr hx hp1 h25 hpr hrx (h2.trans dc)
    (lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < C) h2) (by omega : C < N)) hdef
  have hN : 80000 < N := by
    have h3' := (Nat.mul_le_mul mA (by omega : 13 ≤ r)).trans lb
    have h4' := (Nat.mul_le_mul h3' x17).trans lc
    omega
  have wh : p = 11 ∨ p = 13 := (by decide : ∀ i ∈ Finset.Ico 11 15, Nat.Prime i → i=11 ∨ i=13)
    p (Finset.mem_Ico.mpr ⟨hp1,h25⟩) hp
  have sd (a' b' : ℕ) (ha' : a' ≤ a) (hb' : b' ≤ b) :
      121 * sigmaPE 5 a' * sigmaPE p b' < 2*(81 * 5^a' * p^b') := by
    have hd : 81 * 5^a' * p^b' ∣ A := Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (by rw [he] : 3^4 ∣ 3^e) (pow_dvd_pow 5 ha')) (pow_dvd_pow p hb')
    exact prefix_def hp hp1 hdef (hd.trans da) (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) (by omega))
  have spec (ha2 : 2 ≤ a) : p = 13 ∧ a = 2 ∧ b = 1 := by
    have hp13 : p = 13 := by
      rcases wh with h11|h13
      · have h := sd 2 1 ha2 hb
        rw [h11] at h
        exact False.elim ((by decide : ¬ 121 * sigmaPE 5 2 * sigmaPE 11 1 < 2*(81 * 5^2 * 11^1)) h)
      · exact h13
    refine ⟨hp13,?_,?_⟩
    · by_contra! hne
      have h := sd 3 1 (by omega) hb
      rw [hp13] at h
      exact (by decide : ¬ 121 * sigmaPE 5 3 * sigmaPE 13 1 < 2*(81 * 5^3 * 13^1)) h
    · by_contra! hne
      have h := sd 2 2 ha2 (by omega)
      rw [hp13] at h
      exact (by decide : ¬ 121 * sigmaPE 5 2 * sigmaPE 13 2 < 2*(81 * 5^2 * 13^2)) h
  have one (ha1 : a = 1) : p = 11 := by
    rcases wh with hh|hh
    · exact hh
    · exact False.elim ((Nat.not_lt_of_ge (h13p hh)) (hone hh ha1))
  have high (ha2 : 2 ≤ a) : 387 ≤ r ∧ r < 391 ∨ 399 ≤ r ∧ r < 467 := by
    obtain ⟨hp13,ha2,hb1⟩ := spec ha2
    obtain ⟨hlt,h397,h467⟩ := hcut hp13 ha2 hb1
    have hsa : (∑ d ∈ A.divisors, d) = 52514 := by
      unfold A
      rw [he,ha2,hp13,hb1,sig_mul_pow (by decide) (by decide),sig_mul_pow (by decide) (by decide),
        sum_divisors_prime_pow_eq_sigmaPE Nat.prime_three]
      rfl
    have hA : A = 26325 := by unfold A; rw [he,ha2,hp13,hb1]; rfl
    have hd : A*r ∣ B := Nat.mul_dvd_mul dvd_rfl (dvd_pow_self r (by omega : c ≠ 0))
    have hb' := def_sig (Nat.mul_pos (by omega : 0 < A) hr.pos) (hdef _ (Nat.mem_properDivisors.mpr
      ⟨hd.trans db, lt_of_le_of_lt lb (by omega : B < N)⟩))
    rw [show A*r = A*r^1 by ring, sig_mul_pow hr nr, hsa,sigmaPE_succ_eq r 0,hA,show sigmaPE r 0 = 1 by rfl,pow_one,mul_one] at hb'
    have hh : 387 ≤ r := by omega
    have hne : r < 391 ∨ 399 ≤ r := by
      by_cases hh' : r < 391
      · exact Or.inl hh'
      · have hq : ∀ i ∈ Finset.Ico 391 399, Nat.Prime i → i = 397 := by decide +kernel
        exact Or.inr (by by_contra! h; exact h397 (hq r (Finset.mem_Ico.mpr ⟨by omega,h⟩) hr))
    have h468 : r ≠ 468 := fun h => (by decide +kernel : ¬ Nat.Prime 468) (h ▸ hr)
    omega
  have mB : 200000 ≤ B := by
    have h47 : 47 ≤ r := by
      by_cases ha1 : a = 1
      · exact (h11p (one ha1)).1
      · have := high (by omega); omega
    exact le_trans (by decide : 200000 ≤ 4455*47) ((Nat.mul_le_mul mA h47).trans lb)
  have mC : 20000000 ≤ C := by
    by_cases ha1 : a = 1
    · exact (h11p (one ha1)).2.trans (Nat.le_of_dvd (by omega) h2)
    · have := high (by omega)
      exact (Nat.mul_le_mul mB (by omega : 100 ≤ x)).trans lc
  have low (hb2 : 2 ≤ b) : 49005 ≤ A := by
    have hh : 11^2 ≤ p^b := (Nat.pow_le_pow_left hp1 2).trans (Nat.pow_le_pow_right hp.pos hb2)
    exact Nat.mul_le_mul (Nat.mul_le_mul (by rw [he]; decide : 81 ≤ 3^e) (pow_ge_self (q := 5) (by decide) ha)) hh
  have hnr : 18*r + 1944 ≤ 7*A := by
    by_cases ha1 : a = 1
    · have hp11 := one ha1
      by_cases hb1 : b = 1
      · have hs : (∑ d ∈ A.divisors, d) = 8712 := by
          unfold A
          rw [he,ha1,hp11,hb1,sig_mul_pow (by decide) (by decide),sig_mul_pow (by decide) (by decide),
            sum_divisors_prime_pow_eq_sigmaPE Nat.prime_three]
          rfl
        have hA : A = 4455 := by unfold A;rw [he,ha1,hp11,hb1];rfl
        have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ r)
        have h1 := peel hz nz (by omega : 9 ≤ r) (by omega) (by decide) h0
        have h2 := peel hy ny (by omega : 9 ≤ r) (by omega) (by decide) h1
        have h3 := peel hx nx (by omega : 9 ≤ r) (by omega) (by decide) h2
        have h4 := peel hr nr (by omega : 9 ≤ r) (by omega) (by decide) h3
        unfold Tail at h4
        rw [hs,hA] at h4
        omega
      · have big := low (by omega)
        suffices r < 12000 by omega
        by_contra! hl
        have h1' := (Nat.mul_le_mul big hl).trans lb
        have h2' := (Nat.mul_le_mul h1' (by omega : 12000 ≤ x)).trans lc
        have h3' := (Nat.mul_le_mul h2' (by omega : 12000 ≤ y)).trans ld
        have := Nat.mul_le_mul h3' (by omega : 12000 ≤ z)
        omega
    · have := high (by omega); omega
  have hnx : 18*x + 1944 ≤ 7*B := by
    by_cases big : 500000 ≤ B
    · suffices x < 130000 by omega
      by_contra! hl
      have h1 := (Nat.mul_le_mul big hl).trans lc
      have h2 := (Nat.mul_le_mul h1 (by omega : 130000 ≤ y)).trans ld
      have := Nat.mul_le_mul h2 (by omega : 130000 ≤ z)
      omega
    have ha1 : a = 1 := by
      by_contra! ha1
      have := high (by omega)
      have := (Nat.mul_le_mul mA (by omega : 387 ≤ r)).trans lb
      omega
    have hp11 := one ha1
    have h47 := (h11p hp11).1
    have hb1 : b = 1 := by
      by_contra! hb1
      have := (Nat.mul_le_mul (low (by omega)) h47).trans lb
      omega
    have hc1 : c = 1 := by
      by_contra! hc1
      have hh : 47^2 ≤ r^c := (Nat.pow_le_pow_left h47 2).trans (Nat.pow_le_pow_right hr.pos (by omega))
      have hl : 4455 * 47^2 ≤ B := Nat.mul_le_mul mA hh
      omega
    have hB : B = 4455*r := by unfold B A; rw [he,ha1,hp11,hb1,hc1,pow_one r];rfl
    have hs : (∑ d ∈ B.divisors, d) = 8712*(1+r) := by
      unfold B
      rw [sig_mul_pow hr nr,hc1,sigmaPE_succ_eq r 0,show sigmaPE r 0 = 1 by rfl,mul_one]
      unfold A
      rw [he,ha1,hp11,hb1,sig_mul_pow (by decide) (by decide),sig_mul_pow (by decide) (by decide),
        sum_divisors_prime_pow_eq_sigmaPE Nat.prime_three]
      rfl
    have h0 := close_tail (by omega : 0 < N) hw.1 (by omega : 9 ≤ x)
    have h1 := peel hz nz (by omega : 9 ≤ x) (by omega) (by decide) h0
    have h2 := peel hy ny (by omega : 9 ≤ x) (by omega) (by decide) h1
    have h3 := peel hx nx (by omega : 9 ≤ x) (by omega) (by decide) h2
    unfold Tail at h3
    have hg : (∑ d ∈ B.divisors, d) + 594 ≤ 2*B := by omega
    have hh := Nat.mul_le_mul_right x hg
    rw [Nat.add_mul] at hh
    rw [Nat.mul_sub] at h3
    omega
  have hny : y < 7200000 := by
    by_contra! hl
    have h1 := (Nat.mul_le_mul mC hl).trans ld
    have := Nat.mul_le_mul h1 (by omega : 7200000 ≤ z)
    omega
  have cB : Cov B := advance cA (by omega) dA hr (by omega) nr (by omega)
  have cC : Cov C := advance cB (by omega) dB hx (by omega) nx (by omega)
  have cD : Cov D := advance cC (by omega) dC hy (by omega) ny (by omega)
  have hD : D.Deficient := by
    have hd : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
    exact hdef D (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,hd⟩)
  by_cases hsix : a = 1
  · have h6 : 6 ∣ ∑ d ∈ D.divisors, d := by
      have h := sig_all (e := e) (a := a) (b := b) (c := c) (i := i) (j := j) (k := 0)
        hp hr hx hy hz (by omega) hpr hrx hxy hyz
      simp only [pow_zero, mul_one, sigmaPE] at h
      unfold D C B A
      rw [h]
      have hd : 6 ∣ sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b := by
        rw [hsix]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
    have hlast := last_prime (by omega : 10000 ≤ D) dD hz nz (by omega) h6 hD hw.1
    have cN : Cov N := cov_qlift hz (by omega) nz dD (by omega) cD (by omega) hlast k
    have h6s : 6 ∣ ∑ d ∈ N.divisors, d := by
      unfold N
      rw [sig_mul_pow hz nz]
      exact dvd_mul_of_dvd_left h6 _
    have hs := propsum (by omega : 0 < N)
    have ha' := hw.1
    unfold Nat.Abundant at ha'
    have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
    let t := (∑ d ∈ N.divisors, d) - 2 * N
    have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
      by_cases hi' : 108 ≤ t
      · exact cN t hi' (by unfold t; omega)
      · have hd : 6 ∣ t := Nat.dvd_sub h6s (Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 405).trans dN))
        exact small_six dN (by omega) (by omega) hd
    obtain ⟨T,hT,heq⟩ := ht
    exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)
  
  have ha2 : 2 ≤ a := by omega
  obtain ⟨hp13,ha2e,hb1⟩ := spec ha2
  have hr387 : 387 ≤ r := by have := high ha2; omega
  have largeD : 1000000000000 ≤ D := by
    have h0' : 26325 ≤ A := by unfold A; rw [he,ha2e,hp13,hb1]; decide
    have h3' := (Nat.mul_le_mul h0' hr387).trans lb
    have h4' := (Nat.mul_le_mul h3' (by omega : 389 ≤ x)).trans lc
    exact le_trans (by decide : 1000000000000 ≤ 26325*387*389*391)
      ((Nat.mul_le_mul h4' (by omega : 391 ≤ y)).trans ld)
  have hbound : z < 1000000000 := by
    by_contra! hz'
    have := Nat.mul_le_mul largeD hz'
    omega
  have cN : Cov N := advance cD (by omega) dD hz (by omega) nz (by omega)
  have hsig : 2 ∣ ∑ d ∈ N.divisors, d := by
    unfold N D C B A
    rw [sig_all hp hr hx hy hz (by omega) hpr hrx hxy hyz]
    have hd : 2 ∣ sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b := by rw [hp13,hb1]; exact dvd_mul_of_dvd_right (by decide) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 108 ≤ t
    · exact cN t hi' (by unfold t; omega)
    have hd : 2025 * p ∣ N := by
      have hd' : 2025 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega : 4 ≤ e))
        (pow_dvd_pow 5 (by omega : 2 ≤ a))
      exact (Nat.mul_dvd_mul hd' (dvd_pow_self p (by omega : b ≠ 0))).trans da
    have ht2 : t ≠ 2 := by
      intro h
      have hg : (∑ d ∈ N.divisors, d) = 2 * N + 2 := by unfold t at h; omega
      exact exclude hp hr hx hy hz hp1 hpr hrx hxy hyz he ha2e hb1 hc hi hj hk hn hp13 (high ha2) hdef hg (by decide)
    exact small_even hp13 hd (by omega) (by omega) (by unfold t; omega) ht2
  obtain ⟨T,hT,heq⟩ := ht
  exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1.lean
-- Use the sorted support argument of OddWeirdCover.sorted_support for the first two primes.
private lemma support {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    ∃ u q r s t, n.primeFactors.sort = [3,5,u,q,r,s,t] := by
  have info (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p.Prime ∧ Odd p := by
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, ho.of_dvd_nat hd⟩
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have m3 := hmem (by decide) h3
  have m5 := hmem (by decide) h5
  have ord : n.primeFactors.sort.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  generalize n.primeFactors.sort = L at info hlen m3 m5 ord ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨ha,ord⟩ := List.pairwise_cons.mp ord
  obtain ⟨hb,_⟩ := List.pairwise_cons.mp ord
  have hab := ha b (by simp)
  have a3 : a = 3 := by
    obtain ⟨hp, k,hk⟩ := info a (by simp)
    have := hp.two_le
    rcases List.mem_cons.mp m3 with h | h
    · exact h.symm
    · have := ha 3 h
      omega
  subst a
  have b5 : b = 5 := by
    obtain ⟨hp, k,hk⟩ := info b (by simp)
    rcases List.mem_cons.mp ((List.mem_cons.mp m5).resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hb 5 h
      omega
  exact ⟨c,q,r,s,t, by rw [b5]⟩

end FiveValuations

open FiveValuations

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2.H1 := by
  intro hclose n hn ho ha hdef h3 hc h5 h7 he
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  obtain ⟨u,q,r,s,t,hsort⟩ := support hn0 ho hc h3 h5
  have hi (p : ℕ) (hp : p ∈ [3,5,u,q,r,s,t]) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    rw [← hsort] at hp
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hd' := Nat.dvd_of_mem_primeFactors hm
    exact ⟨hp', ho.of_dvd_nat hd', hp'.factorization_pos_of_dvd hn0 hd'⟩
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have tail : [5,u,q,r,s,t].Pairwise (· < ·) := (List.pairwise_cons.mp horder).2
  obtain ⟨hlu,htu⟩ := List.pairwise_cons.mp tail
  obtain ⟨hl0,ht0⟩ := List.pairwise_cons.mp htu
  have h5u := hlu u (by simp)
  obtain ⟨pu,ou,eu⟩ := hi u (by simp)
  have ⟨_,hu⟩ := ou
  obtain ⟨hl1,ht1⟩ := List.pairwise_cons.mp ht0
  obtain ⟨hl2,ht2⟩ := List.pairwise_cons.mp ht1
  obtain ⟨hl3,_⟩ := List.pairwise_cons.mp ht2
  have huq := hl0 q (by simp)
  have hqr := hl1 r (by simp)
  have hrs := hl2 s (by simp)
  have hst := hl3 t (by simp)
  obtain ⟨pq,oq,eq⟩ := hi q (by simp)
  obtain ⟨pr,orr,er⟩ := hi r (by simp)
  obtain ⟨ps,os,es⟩ := hi s (by simp)
  obtain ⟨pt,ot,et⟩ := hi t (by simp)
  have ⟨_,hq⟩ := oq
  have ⟨_,hr⟩ := orr
  have ⟨_,hs⟩ := os
  have ⟨_,ht⟩ := ot
  have hprod : 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * u ^ n.factorization u *
      q ^ n.factorization q * r ^ n.factorization r * s ^ n.factorization s * t ^ n.factorization t = n := by
    have h := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have h' : (n.primeFactors.sort.map (fun p => p ^ n.factorization p)).prod = n := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      exact h
    rw [hsort] at h'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h'
    simpa only [mul_one, mul_assoc] using h'
  have hne : u ≠ 7 := by
    intro hu7
    have hm : 7 ∈ n.primeFactors.sort := by rw [hsort,hu7]; simp
    exact h7 (Nat.dvd_of_mem_primeFactors (by simpa using hm : 7 ∈ n.primeFactors))
  have h11 : 11 ≤ u := prime_gap pu (a := 8) (by omega) (by decide)
  by_contra hw
  by_cases h25 : 15 ≤ u
  · let xs := [(3,n.factorization 3),(5,n.factorization 5)]
    let ys := [(u,n.factorization u),(q,n.factorization q),(r,n.factorization r),
        (s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.1 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 4 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, (hi 5 (by simp)).2.2, by simp⟩ List.Forall₂.nil), ?_, rfl⟩
      exact ⟨h25, by change 2 < u; omega, pu, ou, eu,
        by change u + 2 ≤ q; omega, by change 2 < q; omega, pq, oq, eq,
        by change q + 2 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  have hone (hu13 : u = 13) (ha1 : n.factorization 5 = 1) : q < 29 := by
    by_contra! hlo
    let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u)]
    let ys := [(q,n.factorization q),(r,n.factorization r),(s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose.2.1 xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 4 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, (hi 5 (by simp)).2.2,fun _ => ha1.symm⟩
          (List.Forall₂.cons ⟨pu,hu13.symm,eu,by simp⟩ List.Forall₂.nil)), ?_, rfl⟩
      exact ⟨hlo, by change 2 < q; omega, pq, oq, eq,
        by change q + 2 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  have hcut (hu13 : u = 13) (ha2 : n.factorization 5 = 2) (hb1 : n.factorization u = 1) :
      q < 469 ∧ q ≠ 397 ∧ q ≠ 467 := by
    refine ⟨?_,?_,?_⟩
    · by_contra! hlo
      let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u)]
      let ys := [(q,n.factorization q),(r,n.factorization r),(s,n.factorization s),(t,n.factorization t)]
      have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
        simpa [xs,ys,mul_assoc] using hprod
      apply hclose.2.2.2.2 xs ys
      · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 4 ≤ n.factorization 3; omega, fun _ => he.symm⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, by change 2 ≤ n.factorization 5; omega,fun _ => ha2.symm⟩
            (List.Forall₂.cons ⟨pu,hu13.symm,eu,fun _ => hb1.symm⟩ List.Forall₂.nil)), ?_, rfl⟩
        exact ⟨hlo, by change 2 < q; omega, pq, oq, eq,
          by change q + 2 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
          by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
          by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
      · constructor
        · intro x hx
          simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact Nat.prime_three
          · exact (by decide : Nat.Prime 5)
          · exact pu
          · exact pq
          · exact pr
          · exact ps
          · exact pt
        · simpa [xs,ys,List.pairwise_cons] using horder
      · rw [hN]; exact hn
      · rw [hN]; exact ⟨ha,hw⟩
      · rw [hN]; exact hdef
    · intro hq
      let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u),(q,n.factorization q)]
      let ys := [(r,n.factorization r),(s,n.factorization s),(t,n.factorization t)]
      have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
        simpa [xs,ys,mul_assoc] using hprod
      apply hclose.2.2.1 xs ys
      · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 4 ≤ n.factorization 3; omega, fun _ => he.symm⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, by change 2 ≤ n.factorization 5; omega,fun _ => ha2.symm⟩
            (List.Forall₂.cons ⟨pu,hu13.symm,eu,fun _ => hb1.symm⟩ (List.Forall₂.cons ⟨pq,hq.symm,eq,by simp⟩ List.Forall₂.nil))), ?_, rfl⟩
        exact ⟨by change 399 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
          by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
          by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
      · constructor
        · intro x hx
          simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact Nat.prime_three
          · exact (by decide : Nat.Prime 5)
          · exact pu
          · exact pq
          · exact pr
          · exact ps
          · exact pt
        · simpa [xs,ys,List.pairwise_cons] using horder
      · rw [hN]; exact hn
      · rw [hN]; exact ⟨ha,hw⟩
      · rw [hN]; exact hdef
    · intro hq
      let xs := [(3,n.factorization 3),(5,n.factorization 5),(u,n.factorization u),(q,n.factorization q)]
      let ys := [(r,n.factorization r),(s,n.factorization s),(t,n.factorization t)]
      have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
        simpa [xs,ys,mul_assoc] using hprod
      apply hclose.2.2.2.1 xs ys
      · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 4 ≤ n.factorization 3; omega, fun _ => he.symm⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, by change 2 ≤ n.factorization 5; omega,fun _ => ha2.symm⟩
            (List.Forall₂.cons ⟨pu,hu13.symm,eu,fun _ => hb1.symm⟩ (List.Forall₂.cons ⟨pq,hq.symm,eq,by simp⟩ List.Forall₂.nil))), ?_, rfl⟩
        exact ⟨by change 469 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
          by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
          by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
      · constructor
        · intro x hx
          simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact Nat.prime_three
          · exact (by decide : Nat.Prime 5)
          · exact pu
          · exact pq
          · exact pr
          · exact ps
          · exact pt
        · simpa [xs,ys,List.pairwise_cons] using horder
      · rw [hN]; exact hn
      · rw [hN]; exact ⟨ha,hw⟩
      · rw [hN]; exact hdef
  exact close pu pq pr ps pt h11 (by omega) (by omega) (by omega) (by omega)
    he (by omega) hone hcut (hi 5 (by simp)).2.2 eu eq er es et (by rw [hprod]; exact hn)
    (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha,hw⟩)
