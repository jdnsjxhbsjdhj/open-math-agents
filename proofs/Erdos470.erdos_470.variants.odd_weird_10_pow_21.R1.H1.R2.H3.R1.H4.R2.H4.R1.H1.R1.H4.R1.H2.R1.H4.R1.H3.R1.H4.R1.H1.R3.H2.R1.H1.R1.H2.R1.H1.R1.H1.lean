import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3,2,true),(5,1,true),(29,1,false),(37,1,false)] 39 5 (10^21) ∧     closes [(3,2,true),(5,2,false)] 31 7 (10^21) ∧     closes [(3,2,true),(5,2,false),(29,1,false),(31,1,false)] 33 5 (10^21) ∧     closes [(3,2,true),(5,2,false),(29,1,false),(37,1,false)] 39 5 (10^21) ∧     closes [(3,2,true),(5,2,false),(29,2,true)] 43 6 (10^21) ∧     closes [(3,2,true),(5,2,false),(29,2,true),(41,1,false),(43,1,false)] 45 4 (10^21) ∧     closes [(3,2,true),(5,2,false),(29,2,true),(41,1,false)] 49 5 (10^21)) →   closes [(3,2,true),(5,1,false)] 25 7 (10^21)

-- For v₅ ≥ 2, handle the residual 29 branch with the proper divisor
-- interval from 37 on 6525. For v₅ = 1, use pairs of initial primes,
-- an interval from 146 and spacing-eight subset sums near the endpoints.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddNineCutoffTwentyFive

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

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

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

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

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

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

private def Cover (m : ℕ) (mass : ℕ := 810) : Prop :=
  ∃ A ⊆ m.properDivisors, mass*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 37 ≤ t → t ≤ (∑ d ∈ A, d) - 37 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 73 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 37 ≤ t → t ≤ ys.sum - 37 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 37 ≤ t → t ≤ (ds ++ ys).sum - 37 →
      ∃ T ⊆ (ds ++ ys).toFinset, ∑ d ∈ T, d = t := by
  induction ds generalizing ys with
  | nil => simpa using hy
  | cons d ds ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hmove : (d :: ds ++ ys).Perm (ds ++ d :: ys) := by
      rw [List.cons_append]
      exact (List.perm_middle).symm
    have hnd' := hmove.nodup_iff.mp hnd
    have hdn : d ∉ ys.toFinset := by
      have hh := (List.nodup_append.mp hnd').2.1
      simpa using (List.nodup_cons.mp hh).1
    have hnext : grow ds (d :: ys).sum = true := by
      rw [List.sum_cons, add_comm]; exact hg.2
    have hsets : (d :: ds ++ ys).toFinset = (ds ++ d :: ys).toFinset := by
      ext x
      rw [List.mem_toFinset, List.mem_toFinset]
      exact hmove.mem_iff
    rw [hmove.sum_eq, hsets]
    apply ih _ hnd' hnext
    intro t ht ht'
    rw [List.sum_cons] at ht'
    rw [List.toFinset_cons]
    by_cases hle : t ≤ ys.sum - 37
    · obtain ⟨T,hT,hs⟩ := hy t ht hle
      exact ⟨T,hT.trans (Finset.subset_insert _ _),hs⟩
    · obtain ⟨T,hT,hs⟩ := hy (t-d) (by omega) (by omega)
      refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
      rw [Finset.sum_insert (fun h => hdn (hT h)),hs]; omega

private lemma grow_scaled {w : ℕ} (hw : 0 < w) (ds : List ℕ) {S T : ℕ}
    (hg : grow ds S = true) (h : w*S ≤ T) : grow (ds.map (w * ·)) T = true := by
  induction ds generalizing S T with
  | nil => rfl
  | cons d ds ih =>
    simp only [grow, List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
    have hc := (Nat.mul_le_mul_left w hg.1).trans h
    rw [mul_add] at hc
    refine ⟨by omega, ih hg.2 ?_⟩
    rw [mul_add]; omega

private def Layer (Z p : ℕ) (ds : List ℕ) (mass : ℕ := 810) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, (Z % d ≠ 0 ∨ d = Z) ∧ (Z*p) % d = 0 ∧ d < Z*p) ∧
  grow ds (mass*Z/1000) = true ∧ mass*(Z*p) ≤ 1000*(ds.sum+(mass*Z/1000))

private lemma extend {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) : Cover (m*p) mass := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; omega
  obtain ⟨hp,hnd,htests,hg,hs⟩ := hl
  obtain ⟨A,hA,hsize,hiv⟩ := hc
  let extra := ds.map (w * ·)
  have hs0 : w * (mass*Z/1000) ≤ A.toList.sum := by
    rw [Finset.sum_toList]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
    rw [hw] at hsize
    have h := Nat.mul_le_mul_left w (Nat.div_mul_le_self (mass*Z) 1000)
    rw [← mul_assoc] at h
    rw [mul_comm 1000]
    exact h.trans (show w*(mass*Z) ≤ 1000*(∑ d ∈ A, d) by rwa [mul_left_comm,mul_comm w Z])
  have hnew : ∀ d ∈ extra, d ∉ m.properDivisors ∧ d ∈ (m*p).properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxm,hxd,hlt⟩ := htests x hx
    rw [hw, mul_comm Z w, mul_assoc]
    refine ⟨?_, ?_⟩
    · intro hv
      obtain ⟨hdv,hlt'⟩ := Nat.mem_properDivisors.mp hv
      rcases hxm with hne|rfl
      · exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left hw' hdv))
      · exact lt_irrefl _ hlt'
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (Nat.dvd_of_mod_eq_zero hxd),
      Nat.mul_lt_mul_of_pos_left hlt hw'⟩
  have hnodup : (extra ++ A.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hw' h), Finset.nodup_toList _, ?_⟩
    intro d hd x hx hdx
    subst x
    exact (hnew d hd).1 (hA (Finset.mem_toList.mp hx))
  have hsub : (extra ++ A.toList).toFinset ⊆ (m*p).properDivisors := by
    intro d hd
    rcases List.mem_append.mp (List.mem_toFinset.mp hd) with h|h
    · exact (hnew d h).2
    · obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp (hA (Finset.mem_toList.mp h))
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdv _, hlt.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  have hsum : (∑ d ∈ (extra ++ A.toList).toFinset, d) = (extra ++ A.toList).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  refine ⟨_, hsub, ?_, ?_⟩
  · rw [hsum, List.sum_append]
    have hmul : extra.sum = w * ds.sum := by
      unfold extra
      simpa using (List.sum_map_mul_left ds id w)
    rw [hmul, hw]
    have h1 := Nat.mul_le_mul_left w hs
    rw [mul_left_comm w 1000, mul_add, mul_left_comm w mass, ← mul_assoc w Z, mul_comm w Z] at h1
    omega
  · rw [hsum]
    apply grow_valid _ _ hnodup (grow_scaled hw' ds hg hs0)
    simpa using hiv

private lemma iterate_layer {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) (e : ℕ) : Cover (m*p^e) mass := by
  induction e with
  | zero => simpa using hc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend (Nat.mul_pos h0 (pow_pos hl.1 _)) (dvd_mul_of_dvd_left hd _) ih hl

private def seed : List ℕ := [2175, 1305, 725, 435, 261, 225, 145, 87, 75, 45, 29, 25, 15, 9, 5, 3, 1]
private def ds5 : List ℕ := [125, 375, 1125, 3625, 6525, 10875]
private def ds29 : List ℕ := [841, 2523, 4205, 6525, 7569, 12615, 21025, 37845, 63075]

private lemma core_cover {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : Cover (3^2*5^a*29^b) := by
  have hn : seed.Nodup := by decide +kernel
  have hseed : ∀ d ∈ seed, 6525 % d = 0 ∧ d < 6525 := by decide +kernel
  have hm : 810*6525 ≤ 1000*seed.sum := by decide +kernel
  have hi : ∃ L ∈ subsetSumIvs seed, L.1 ≤ 37 ∧ seed.sum-37 ≤ L.2 := by decide +kernel
  obtain ⟨L,hL,h1,h2⟩ := hi
  have l5 : Layer 6525 5 ds5 810 := by unfold Layer; decide +kernel
  have l29 : Layer 6525 29 ds29 810 := by unfold Layer; decide +kernel
  have init : Cover 6525 810 := by
    refine ⟨seed.toFinset,?_,?_,?_⟩
    · intro d hd
      obtain ⟨hdv,hlt⟩ := hseed d (List.mem_toFinset.mp hd)
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
    · rw [List.sum_toFinset _ hn]; simpa using hm
    · rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun',id_eq]
      exact fun t ht ht' => validIvs_subsetSumIvs seed hn _ hL t (by omega) (by omega)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  have c5 := iterate_layer (by decide) dvd_rfl init l5 a
  convert iterate_layer (by positivity) (dvd_mul_right _ _) c5 l29 b using 1
  ring

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (74 + p * 37) ≤ 810*m) : Cover (m * p^a) := by
  obtain ⟨A,hsub,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym (by decide) hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, ?_, ?_⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [hS, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV

private def smallPrimes := 200560490130
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (41 ≤ p ∧ p.gcd smallPrimes = 1)

private def exps := (List.range 6).map (· + 1)

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def impossible (m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S))

private def checkZ (w b m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*w^5) || impossible m S d ||
    (decide (10^21 ≤ m*1400^5) && (candidates 1400).all fun z =>
      decide (z ≤ w ∨ 10^21 ≤ m*z^5 ∨ (b = 2 ∧ z ≠ 47)) ||
        exps.all fun e => decide (10^21 ≤ m*z^e*z^4) || impossible (m*z^e) (S*sigmaPE z e) d)

private def checkW (b m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*41^6 ∨ d % Nat.gcd (2*m) S ≠ 0) ||
    (candidates 90).all fun w =>
      decide (10^21 ≤ m*w^6 ∨ (b = 2 ∧ w ≠ 41)) ||
        exps.all fun c => checkZ w b (m*w^c) (S*sigmaPE w c) d

set_option maxHeartbeats 9000000 in
private lemma core_ok : ((List.range 12).map (· + 2)).all (fun a =>
    exps.all fun b => [2,7,11,22].all
      (checkW b (3^2*5^a*29^b) (13*sigmaPE 5 a*sigmaPE 29 b))) = true := by
  decide +kernel


private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 41 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 31) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19*23*29*31)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 41 ≤ p) :
    p ∈ candidates u := List.mem_filter.mpr ⟨List.mem_range.mpr hh, decide_eq_true ⟨hl,coprime_small hp hl⟩⟩

private lemma gcd_eq {m S x y d : ℕ} (he : 2*m*x+d = S*y) : d % Nat.gcd (2*m) S = 0 := by
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma inverse {m S x y d w g : ℕ} (he : 2*m*x+d = S*y) (hmod : (2*m*w+g) % S = 0) :
    g*x % S = w*d % S := by
  have hh : (2*m*w+g)*x + w*d = S*(w*y) + g*x := by linear_combination w * he
  have h := congrArg (· % S) hh
  rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
    Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at h
  exact h.symm

private lemma imp_false {m S d x y : ℕ} (hb : m*x < 10^21) (he : 2*m*x+d = S*y)
    (h : impossible m S d = true) : False := by
  simp only [impossible, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg,hmod,hb'⟩ := h.resolve_left (not_not_intro (gcd_eq he))
  rw [← inverse he hmod] at hb'
  have hu := hb'.trans (Nat.mul_le_mul_left m (Nat.mod_le _ _))
  rw [mul_left_comm m] at hu
  exact (Nat.mul_lt_mul_of_pos_left hb hg).not_ge hu

private lemma exp_mem {a : ℕ} (ha : 1 ≤ a) (ha' : a < 7) : a ∈ exps :=
  List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩

private lemma cut {m x y k t : ℕ} (h : m*x < 10^21) (hx : y^k ≤ x) (hc : 10^21 ≤ m*t^k) : y < t := by
  by_contra! hn
  exact h.not_ge (hc.trans (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hn k).trans hx)))

private lemma no_gap {a b w z p q r s c e i j k l d : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (ha1 : a < 14) (hb1 : b < 7)
    (hw : w.Prime) (hz : z.Prime) (hw0 : 41 ≤ w) (hwz : w < z)
    (hw1 : w < 90) (hbranch : b = 2 → w = 41 ∧ z = 47)
    (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc1 : c < 7) (he1 : e < 7)
    (hd : d ∈ ([2,7,11,22] : List ℕ)) (hsize : 3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21)
    (heq : 2*(3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l)+d =
      13*sigmaPE 5 a*sigmaPE 29 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) : False := by
  let m := 3^2*5^a*29^b
  let S := 13*sigmaPE 5 a*sigmaPE 29 b
  let M := m*w^c
  let A := S*sigmaPE w c
  let P := M*z^e
  let T := A*sigmaPE z e
  have hb2 : M*(z^e*p^i*q^j*r^k*s^l) < 10^21 := by simpa only [M,m,mul_assoc] using hsize
  have hb3 : P*(p^i*q^j*r^k*s^l) < 10^21 := by simpa only [P,M,m,mul_assoc] using hsize
  have eq1 : 2*m*(w^c*z^e*p^i*q^j*r^k*s^l)+d =
      S*(sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [S,m,mul_assoc] using heq
  have eq2 : 2*M*(z^e*p^i*q^j*r^k*s^l)+d =
      A*(sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [A,M,S,m,mul_assoc] using heq
  have eq3 : 2*P*(p^i*q^j*r^k*s^l)+d = T*(sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [P,M,m,T,A,S,mul_assoc] using heq
  have hw6 : m*w^6 < 10^21 := by
    rw [show w^6 = w^1*w^1*w^1*w^1*w^1*w^1 by ring]
    apply lt_of_le_of_lt _ hsize
    unfold m
    simp only [← mul_assoc]
    gcongr <;> omega
  have hw6' := (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hw0 6)).trans_lt hw6
  have hz5 : z^5 ≤ z^e*p^i*q^j*r^k*s^l := by
    rw [show z^5 = z^1*z^1*z^1*z^1*z^1 by ring]
    gcongr <;> omega
  have hz4 : z^4 ≤ p^i*q^j*r^k*s^l := by
    rw [show z^4 = z^1*z^1*z^1*z^1 by ring]
    gcongr <;> omega
  have ca := List.all_eq_true.mp core_ok a (List.mem_map.mpr ⟨a-2,List.mem_range.mpr (by omega),by omega⟩)
  have cb := List.all_eq_true.mp ca b (exp_mem hb hb1)
  have c2 := List.all_eq_true.mp cb d hd
  simp only [checkW, Bool.or_eq_true, decide_eq_true_eq] at c2
  have c3 := c2.resolve_left (not_or.mpr ⟨hw6'.not_ge,not_not_intro (gcd_eq eq1)⟩)
  have cw := List.all_eq_true.mp c3 w (candidate_mem hw1 hw hw0)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cw
  have c4 := List.all_eq_true.mp (cw.resolve_left (not_or.mpr ⟨hw6.not_ge,
    fun h => h.2 (hbranch h.1).1⟩)) c (exp_mem hc hc1)
  simp only [checkZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c4
  have c5 := c4.resolve_left (not_or.mpr ⟨((Nat.mul_le_mul_left M ((Nat.pow_le_pow_left hwz.le 5).trans hz5)).trans_lt hb2).not_ge,
    imp_false hb2 eq2⟩)
  have cz := List.all_eq_true.mp c5.2 z (candidate_mem (cut hb2 hz5 c5.1) hz (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cz
  have c6 := List.all_eq_true.mp (cz.resolve_left (not_or.mpr ⟨hwz.not_ge,not_or.mpr
    ⟨((Nat.mul_le_mul_left M hz5).trans_lt hb2).not_ge,fun h => h.2 (hbranch h.1).2⟩⟩)) e (exp_mem he he1)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c6
  exact imp_false hb3 eq3 (c6.resolve_left ((Nat.mul_le_mul_left P hz4).trans_lt hb3).not_ge)

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma deficiency_bound {m : ℕ} (h0 : 0 < m) (hd : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [← Nat.insert_self_properDivisors h0.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  have h : ∑ d ∈ m.properDivisors, d < m := hd
  omega


private def DivisorSum (m S : ℕ) : Prop := (∑ d ∈ m.divisors, d) = S

private lemma core_sum (a b : ℕ) : DivisorSum (3^2*5^a*29^b) (13*sigmaPE 5 a*sigmaPE 29 b) := by
  let L : List (ℕ × ℕ) := [(3,2),(5,a),(29,b)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl <;> dsimp only <;> decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L])
  simpa only [DivisorSum, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc, pow_one, show sigmaPE 3 2 = 13 by decide] using hsig

private lemma DivisorSum.extend {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) (e : ℕ) : DivisorSum (m*p^e) (S*sigmaPE p e) := by
  unfold DivisorSum at *
  rw [sum_divisors_mul_coprime ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e),
    sum_divisors_prime_pow_eq_sigmaPE hp, h]

private lemma DivisorSum.one {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) : DivisorSum (m*p) (S*(p+1)) := by
  simpa [sigmaPE,add_comm] using h.extend hp hc 1

private lemma core_coprime {p : ℕ} (hp : p.Prime) (hp0 : 29 < p) (a b : ℕ) :
    ¬p ∣ 3^2*5^a*29^b := by
  apply not_dvd_extend b hp _ (by decide) hp0
  apply not_dvd_extend a hp _ (by decide) (by omega)
  exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

private lemma divisors_deficient {n P t : ℕ} (hn : n = P*t) (hP : 0 < P) (ht : 1 < t)
    (h : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ ⦃M A : ℕ⦄, M ∣ P → DivisorSum M A → A < 2*M := by
  intro M A hd hs
  rw [← show (∑ d ∈ M.divisors, d) = A from hs]
  apply deficiency_bound (Nat.pos_of_dvd_of_pos hd hP)
  apply h
  rw [hn]
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,
    (Nat.le_of_dvd hP hd).trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left ht hP)⟩

set_option maxHeartbeats 1500000 in
private lemma aux_bounds {a b w z p q r s c e i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hw0 : 41 ≤ w) (hz0 : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    a < 14 ∧ b < 7 ∧ c < 7 ∧ e < 7 ∧ i < 7 ∧ z < 1400 ∧ p < 3500 ∧ q < 16000 ∧
    r < 320000 ∧ s < 2700000000 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! hh
    suffices 3^2*5^14*29^1*41^1*41^1*41^1*41^1*41^1*41^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^7*41^1*41^1*41^1*41^1*41^1*41^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^1*41^7*41^1*41^1*41^1*41^1*41^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^1*41^1*41^7*41^1*41^1*41^1*41^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^1*41^1*41^1*41^7*41^1*41^1*41^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^1*41^1*1400^1*1400^1*1400^1*1400^1*1400^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^1*41^1*41^1*3500^1*3500^1*3500^1*3500^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^1*41^1*41^1*41^1*16000^1*16000^1*16000^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^1*41^1*41^1*41^1*41^1*320000^1*320000^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*29^1*41^1*41^1*41^1*41^1*41^1*2700000000^1 ≤
        3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

set_option maxHeartbeats 1200000 in
private lemma full_cover {a b w z p q r s c e i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hw0 : 41 ≤ w) (hz0 : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21)
    (hw1 : w.Prime) (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) :
    (w < 90 → Cover (3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l)) ∧
    DivisorSum (3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k)
      (13*sigmaPE 5 a*sigmaPE 29 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k) ∧
    DivisorSum (3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l)
      (13*sigmaPE 5 a*sigmaPE 29 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
  obtain ⟨_,_,_,_,_,hz1,hp1,hq1,hr1,hs1⟩ := aux_bounds ha hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize
  have cw {v : ℕ} (hv : v.Prime) (hv0 : 29 < v) := core_coprime hv hv0 a b
  have cz {v : ℕ} (hv : v.Prime) (hv0 : w < v) := not_dvd_extend c hv (cw hv (by omega)) hw1.pos hv0
  have cp {v : ℕ} (hv : v.Prime) (hv0 : z < v) := not_dvd_extend e hv (cz hv (by omega)) hz.pos hv0
  have cq {v : ℕ} (hv : v.Prime) (hv0 : p < v) := not_dvd_extend i hv (cp hv (by omega)) hp.pos hv0
  have cr {v : ℕ} (hv : v.Prime) (hv0 : q < v) := not_dvd_extend j hv (cq hv (by omega)) hq.pos hv0
  have cs := not_dvd_extend k hs (cr hs (by omega)) hr.pos hrs
  have s1 := (core_sum a b).extend hw1 (cw hw1 (by omega)) c
  have s2 := s1.extend hz (cz hz (by omega)) e
  have s3 := s2.extend hp (cp hp (by omega)) i
  have s4 := s3.extend hq (cq hq (by omega)) j
  have s5 := s4.extend hr (cr hr (by omega)) k
  have s6 := s5.extend hs cs l
  refine ⟨?_,s5,s6⟩
  intro hw2
  have hm1 : 3^2*5^2*29^1*41^1 ≤ 3^2*5^a*29^b*w^c := by gcongr <;> omega
  have hm0 : 3^2*5^2*29^1 ≤ 3^2*5^a*29^b := by gcongr <;> omega
  have c1 := lift_cover c (core_cover ha hb) hw1 (cw hw1 (by omega)) (by omega)
  have c2 := lift_cover e c1 hz (cz hz (by omega)) (by omega)
  have hm2 := Nat.mul_le_mul hm1 ((by omega : 41 ≤ z).trans (Nat.le_self_pow (by omega : e ≠ 0) z))
  have c3 := lift_cover i c2 hp (cp hp (by omega)) (by omega)
  have hm3 := Nat.mul_le_mul hm2 ((by omega : 41 ≤ p).trans (Nat.le_self_pow (by omega : i ≠ 0) p))
  have c4 := lift_cover j c3 hq (cq hq (by omega)) (by omega)
  have hm4 := Nat.mul_le_mul hm3 ((by omega : 41 ≤ q).trans (Nat.le_self_pow (by omega : j ≠ 0) q))
  have c5 := lift_cover k c4 hr (cr hr (by omega)) (by omega)
  have hm5 := Nat.mul_le_mul hm4 ((by omega : 41 ≤ r).trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have c6 := lift_cover l c5 hs cs (by omega)
  exact c6

private def tinySeed225 : List ℕ := [75,45,25,15,9,5,3,1]


private lemma tinyMany {n d : ℕ} (hcore : 225 ∣ n) (hn : 225 ≤ n) (hd : 0 < d) (hd' : d < 36)
    (hrep : d ∉ ([2,7,11,22] : List ℕ)) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have hsub : tinySeed225.toFinset ⊆ n.properDivisors := by
    have ck : tinySeed225.all (fun x => decide (225 % x = 0 ∧ x < 225)) = true := by decide +kernel
    intro x hx
    obtain ⟨hxv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck x (List.mem_toFinset.mp hx))
    exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxv).trans hcore,hlt.trans_le hn⟩
  have hiv := validIvs_subsetSumIvs tinySeed225 (nodup_of_nodupBool (by decide +kernel : nodupBool tinySeed225 = true))
  simp only [List.mem_cons,List.not_mem_nil] at hrep
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ tinySeed225.toFinset, ∑ x ∈ T, x = d := by
    by_cases h : d = 1
    · exact hiv (0,1) (by decide +kernel) _ (by omega) (by omega)
    by_cases h' : d ≤ 6
    · exact hiv (3,6) (by decide +kernel) _ (by omega) (by omega)
    by_cases h'' : d ≤ 10
    · exact hiv (8,10) (by decide +kernel) _ (by omega) (by omega)
    by_cases h21 : d ≤ 21
    · exact hiv (12,21) (by decide +kernel) _ (by omega) (by omega)
    exact hiv (23,35) (by decide +kernel) _ (by omega) (by omega)
  exact ⟨T,hT.trans hsub,ht⟩

-- If the divisor sum lacks two factors of two, at most one of the six
-- powers starting with 37 can have exponent one. Propagate both bounds.
private def Weight (m S a b : ℕ) : Prop := (¬2 ∣ S → a ≤ m) ∧ (¬4 ∣ S → b ≤ m)

private lemma Weight.next {m S a b p e t : ℕ} (h : Weight m S a b)
    (hp : p.Prime) (ht : 3 ≤ t) (htp : t ≤ p) (he : 1 ≤ e) (hab : a ≤ b*t) :
    Weight (m*p^e) (S*sigmaPE p e) (a*t^2) (a*t) := by
  have square (hn : ¬2 ∣ sigmaPE p e) : t^2 ≤ p^e := by
    have he2 : 2 ≤ e := by
      by_contra! hh
      have : e = 1 := by omega
      subst e
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
      apply hn
      simp [sigmaPE]
      exact ⟨u+1,by omega⟩
    gcongr; omega
  constructor
  · intro hn
    exact Nat.mul_le_mul (h.1 (fun hv => hn (dvd_mul_of_dvd_left hv _)))
      (square (fun hv => hn (dvd_mul_of_dvd_right hv _)))
  intro hn
  by_cases hS : 2 ∣ S
  · have hpe := square (fun hv => hn (Nat.mul_dvd_mul hS hv))
    have hmb := h.2 (fun hv => hn (dvd_mul_of_dvd_left hv _))
    exact (Nat.mul_le_mul_right _ hab).trans (by rw [mul_assoc,← sq]; exact Nat.mul_le_mul hmb hpe)
  exact Nat.mul_le_mul (h.1 hS) (htp.trans (Nat.le_self_pow (by omega) _))

set_option maxHeartbeats 1800000 in
private lemma main_step {n a b w z p q r s c e i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hw0 : 41 ≤ w) (hc : 1 ≤ c) (hbranch : b = 2 → w = 41 ∧ z = 47) (hw1 : w.Prime) (hz : z.Prime) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hz0 : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k*s^l) (hsize : n < 10^21)
    (hw : n.Weird) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let P := 3^2*5^a*29^b*w^c*z^e*p^i*q^j*r^k
  let S := 13*sigmaPE 5 a*sigmaPE 29 b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hn' : n = P*s^l := hn
  have hwpos := hw1.pos
  have hzpos := hz.pos
  have hppos := hp.pos
  have hqpos := hq.pos
  have hrpos := hr.pos
  have hspos := hs.pos
  have hnpos : 0 < n := by rw [hn]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hd' := divisors_deficient hn' hP (hs.one_lt.trans_le (Nat.le_self_pow (by omega : l ≠ 0) s)) hd
  rw [hn] at hsize
  obtain ⟨cov,hS,h4⟩ := full_cover ha hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize hw1 hz hp hq hr hs
  have hdef : S < 2*P := hd' dvd_rfl hS
  change DivisorSum _ (S*sigmaPE s l) at h4
  rw [← hn] at h4
  have hs1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) (by omega : 23 ≤ s) l
  have hu : S*sigmaPE s l*22 ≤ 46*n := by
    rw [hn']
    have h := Nat.mul_le_mul hdef.le hs1.le
    convert h using 1 <;> ring
  have h225 : 225 ∣ n := by
    rw [hn]
    iterate 7 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (dvd_refl (3^2)) (Nat.pow_dvd_pow 5 ha)
  have hn0 := Nat.le_of_dvd hnpos h225
  have hab' : 2*n < S*sigmaPE s l := by
    unfold DivisorSum at h4
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at h4
    have ha' : n < ∑ d ∈ n.properDivisors, d := hw.1
    omega
  have hw2 : w < 90 := by
    by_contra! hbound
    have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_rfl : (13:ℕ) ≤ 13)
          (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 29) le_rfl b).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) le_rfl a).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 90) hbound c).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 90) (by omega : 90 ≤ z) e).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 90) (by omega : 90 ≤ p) i).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 90) (by omega : 90 ≤ q) j).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 90) (by omega : 90 ≤ r) k).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 90) (by omega : 90 ≤ s) l).le
    have hi' : S*sigmaPE s l*(3^2*28*4*89^6) ≤ n*(13*29*5*90^6) := by
      rw [hn]
      dsimp only [S]
      norm_num at ub
      convert Nat.mul_le_mul_right (3^2) ub using 1 <;> ring
    omega
  obtain ⟨A,hA,hB,hiv⟩ := cov hw2
  rw [← hn] at hA hB
  let d := S*sigmaPE s l - 2*n
  have hpos : 0 < d := Nat.sub_pos_of_lt hab'
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
    by_cases h : 37 ≤ d
    · obtain ⟨T,hT,ht⟩ := hiv d h (by unfold d; omega)
      exact ⟨T,hT.trans hA,ht⟩
    by_cases hrep : d ∈ ([2,7,11,22] : List ℕ)
    · obtain ⟨ha1,hb1,hc1,he1,_,_⟩ := aux_bounds ha hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize
      have heq : 2*n+d = S*sigmaPE s l := Nat.add_sub_of_le hab'.le
      rw [hn] at heq
      exact False.elim (no_gap ha hb ha1 hb1 hw1 hz hw0 hz0 hw2 hbranch hzp hpq hqr hrs hc he hi hj hk hl hc1 he1 hrep hsize heq)
    have hbase : Weight (3^2*5^a*29^b) (13*sigmaPE 5 a*sigmaPE 29 b) (3^2*5^2*29) (3^2*5^2*29) := by
      have hlow : 3^2*5^2*29^1 ≤ 3^2*5^a*29^b := by gcongr <;> omega
      exact ⟨fun _ => hlow,fun _ => hlow⟩
    have h37 := hbase.next hw1 (by decide : 3 ≤ 41) hw0 hc (by decide)
    have hz' := h37.next hz (by decide : 3 ≤ 41) (by omega) he (by decide)
    have hp' := hz'.next hp (by decide : 3 ≤ 41) (by omega) hi (by decide)
    have hq' := hp'.next hq (by decide : 3 ≤ 41) (by omega) hj (by decide)
    have hr' := hq'.next hr (by decide : 3 ≤ 41) (by omega) hk (by decide)
    have hs' := hr'.next hs (by decide : 3 ≤ 41) (by omega) hl (by decide)
    have hs4 : 4 ∣ S*sigmaPE s l := by
      by_contra hh
      exact hsize.not_ge (le_trans (by decide) (hs'.2 hh))
    have hodd : Odd n := by
      rw [hn]
      repeat' first | apply Odd.mul | apply Odd.pow | exact hw1.odd_of_ne_two (by omega) | exact hz.odd_of_ne_two (by omega) | exact hp.odd_of_ne_two (by omega) | exact hq.odd_of_ne_two (by omega) | exact hr.odd_of_ne_two (by omega) | exact hs.odd_of_ne_two (by omega) | decide
    obtain ⟨v,hv⟩ := hs4
    obtain ⟨u,hu'⟩ := hodd
    have hd36 : d < 36 := by unfold d at h ⊢; omega
    exact tinyMany h225 hn0 hpos hd36 hrep
  unfold DivisorSum at h4
  exact hw.2 (pseudoperfect_of_complement hnpos (by rw [h4]; exact hab') hT (by rw [h4]; exact ht))

namespace Once

private def Dense (A : Finset ℕ) : Prop :=
  ∀ x : ℕ, x < 146 → ∃ T ⊆ A, x ≤ ∑ d ∈ T, d ∧ ∑ d ∈ T, d ≤ x+7

private lemma Dense.mono {A B : Finset ℕ} (h : Dense A) (hi : A ⊆ B) : Dense B := by
  intro x hx
  obtain ⟨T,ht,hv⟩ := h x hx
  exact ⟨T,ht.trans hi,hv⟩

private lemma dense {A : Finset ℕ} {S : ℕ} (ht : Dense A)
    (hs : ∑ d ∈ A, d = S) (hS : 292 ≤ S)
    (hc : ∀ t, 146 ≤ t → t ≤ S-146 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    {x : ℕ} (hx : x < S) : ∃ T ⊆ A, x ≤ ∑ d ∈ T, d ∧ ∑ d ∈ T, d ≤ x+7 := by
  by_cases h : x < 146
  · exact ht x h
  by_cases h' : x ≤ S-146
  · obtain ⟨T,hT,he⟩ := hc x (by omega) h'
    exact ⟨T,hT,by omega,by omega⟩
  by_cases h'' : S ≤ x+7
  · exact ⟨A,Finset.Subset.rfl,by omega,by omega⟩
  obtain ⟨T,hT,h1,h2⟩ := ht (S-x-7) (by omega)
  have he := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  refine ⟨A \ T, Finset.sdiff_subset, ?_, ?_⟩ <;> omega

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {p : ℕ}
    (hsmall : Dense A) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 292 + 8*p ≤ (∑ d ∈ A, d))
    (hcov : ∀ t, 146 ≤ t → t ≤ (∑ d ∈ A, d) - 146 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ, Dense B ∧
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, 146 ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - 146 → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 292 ≤ S := by omega
  induction a with
  | zero =>
    refine ⟨A, hsmall, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBtiny, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 292 ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, hsmall.mono Finset.subset_union_left, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      let q := min Sk ((t - 146) / p)
      obtain ⟨T2,hT2,h1,h2,h3⟩ : ∃ T ⊆ Bk, q ≤ (∑ d ∈ T, d)+7 ∧ (∑ d ∈ T, d) ≤ q ∧ (q = Sk → (∑ d ∈ T, d) = Sk) := by
        by_cases h : q < 7
        · exact ⟨∅,Finset.empty_subset _,by simp; omega,by simp,by omega⟩
        by_cases h' : q = Sk
        · exact ⟨Bk,Finset.Subset.rfl,by rw [h',hBk_sum]; omega,by rw [h',hBk_sum],fun _ => hBk_sum⟩
        have hq : q ≤ Sk := min_le_left _ _
        obtain ⟨T,hT,hlo,hhi⟩ := dense hBtiny hBk_sum h2L_k hBk_cov (show q-7 < Sk by omega)
        have he := Nat.sub_add_cancel (show 7 ≤ q by omega)
        exact ⟨T,hT,by omega,hhi.trans he.le,fun hq => (h' hq).elim⟩
      let y := ∑ d ∈ T2, d
      change q ≤ y+7 at h1
      change y ≤ q at h2
      have hpq : p*y ≤ t-146 := (Nat.mul_le_mul_left p (h2.trans (min_le_right _ _))).trans (Nat.mul_div_le _ _)
      have hu : t - p*y ≤ S-146 := by
        by_cases h : Sk ≤ (t-146)/p
        · have hq : q = Sk := min_eq_left h
          have : y = Sk := h3 hq
          rw [this]; omega
        have hq : q = (t-146)/p := min_eq_right (by omega)
        have h3 := Nat.mul_le_mul_left p h1
        rw [mul_add,hq] at h3
        have h4 := Nat.div_add_mod (t-146) p
        have h5 := Nat.mod_lt (t-146) (by omega : 0 < p)
        omega
      obtain ⟨T1,hT1,hs1⟩ := hcov (t-p*y) (by omega) hu
      let T2' := T2.image (· * p)
      have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
      have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
      have hT2'_sum : ∑ d ∈ T2', d = p*y := by
        rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),← Finset.sum_mul]
        exact mul_comm _ _
      refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisjT,hs1,hT2'_sum]; omega


private def Cover (m : ℕ) (mass : ℕ := 800) : Prop :=
  ∃ A ⊆ m.properDivisors, Dense A ∧ mass*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 146 ≤ t → t ≤ (∑ d ∈ A, d) - 146 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 291 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 146 ≤ t → t ≤ ys.sum - 146 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 146 ≤ t → t ≤ (ds ++ ys).sum - 146 →
      ∃ T ⊆ (ds ++ ys).toFinset, ∑ d ∈ T, d = t := by
  induction ds generalizing ys with
  | nil => simpa using hy
  | cons d ds ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hmove : (d :: ds ++ ys).Perm (ds ++ d :: ys) := by
      rw [List.cons_append]
      exact (List.perm_middle).symm
    have hnd' := hmove.nodup_iff.mp hnd
    have hdn : d ∉ ys.toFinset := by
      have hh := (List.nodup_append.mp hnd').2.1
      simpa using (List.nodup_cons.mp hh).1
    have hnext : grow ds (d :: ys).sum = true := by
      rw [List.sum_cons, add_comm]; exact hg.2
    have hsets : (d :: ds ++ ys).toFinset = (ds ++ d :: ys).toFinset := by
      ext x
      rw [List.mem_toFinset, List.mem_toFinset]
      exact hmove.mem_iff
    rw [hmove.sum_eq, hsets]
    apply ih _ hnd' hnext
    intro t ht ht'
    rw [List.sum_cons] at ht'
    rw [List.toFinset_cons]
    by_cases hle : t ≤ ys.sum - 146
    · obtain ⟨T,hT,hs⟩ := hy t ht hle
      exact ⟨T,hT.trans (Finset.subset_insert _ _),hs⟩
    · obtain ⟨T,hT,hs⟩ := hy (t-d) (by omega) (by omega)
      refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
      rw [Finset.sum_insert (fun h => hdn (hT h)),hs]; omega

private lemma grow_scaled {w : ℕ} (hw : 0 < w) (ds : List ℕ) {S T : ℕ}
    (hg : grow ds S = true) (h : w*S ≤ T) : grow (ds.map (w * ·)) T = true := by
  induction ds generalizing S T with
  | nil => rfl
  | cons d ds ih =>
    simp only [grow, List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
    have hc := (Nat.mul_le_mul_left w hg.1).trans h
    rw [mul_add] at hc
    refine ⟨by omega, ih hg.2 ?_⟩
    rw [mul_add]; omega

private def Layer (Z p : ℕ) (ds : List ℕ) (mass : ℕ := 800) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, (Z % d ≠ 0 ∨ d = Z) ∧ (Z*p) % d = 0 ∧ d < Z*p) ∧
  grow ds (mass*Z/1000) = true ∧ mass*(Z*p) ≤ 1000*(ds.sum+(mass*Z/1000))

private lemma extend {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) : Cover (m*p) mass := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; omega
  obtain ⟨hp,hnd,htests,hg,hs⟩ := hl
  obtain ⟨A,hA,hsm,hsize,hiv⟩ := hc
  let extra := ds.map (w * ·)
  have hs0 : w * (mass*Z/1000) ≤ A.toList.sum := by
    rw [Finset.sum_toList]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
    rw [hw] at hsize
    have h := Nat.mul_le_mul_left w (Nat.div_mul_le_self (mass*Z) 1000)
    rw [← mul_assoc] at h
    rw [mul_comm 1000]
    exact h.trans (show w*(mass*Z) ≤ 1000*(∑ d ∈ A, d) by rwa [mul_left_comm,mul_comm w Z])
  have hnew : ∀ d ∈ extra, d ∉ m.properDivisors ∧ d ∈ (m*p).properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxm,hxd,hlt⟩ := htests x hx
    rw [hw, mul_comm Z w, mul_assoc]
    refine ⟨?_, ?_⟩
    · intro hv
      obtain ⟨hdv,hlt'⟩ := Nat.mem_properDivisors.mp hv
      rcases hxm with hne|rfl
      · exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left hw' hdv))
      · exact lt_irrefl _ hlt'
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (Nat.dvd_of_mod_eq_zero hxd),
      Nat.mul_lt_mul_of_pos_left hlt hw'⟩
  have hnodup : (extra ++ A.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hw' h), Finset.nodup_toList _, ?_⟩
    intro d hd x hx hdx
    subst x
    exact (hnew d hd).1 (hA (Finset.mem_toList.mp hx))
  have hsub : (extra ++ A.toList).toFinset ⊆ (m*p).properDivisors := by
    intro d hd
    rcases List.mem_append.mp (List.mem_toFinset.mp hd) with h|h
    · exact (hnew d h).2
    · obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp (hA (Finset.mem_toList.mp h))
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdv _, hlt.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  have hsum : (∑ d ∈ (extra ++ A.toList).toFinset, d) = (extra ++ A.toList).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  refine ⟨_, hsub, ?_, ?_, ?_⟩
  · apply hsm.mono
    intro d hd
    exact List.mem_toFinset.mpr (List.mem_append_right _ (Finset.mem_toList.mpr hd))
  · rw [hsum, List.sum_append]
    have hmul : extra.sum = w * ds.sum := by
      unfold extra
      simpa using (List.sum_map_mul_left ds id w)
    rw [hmul, hw]
    have h1 := Nat.mul_le_mul_left w hs
    rw [mul_left_comm w 1000, mul_add, mul_left_comm w mass, ← mul_assoc w Z, mul_comm w Z] at h1
    omega
  · rw [hsum]
    apply grow_valid _ _ hnodup (grow_scaled hw' ds hg hs0)
    simpa using hiv

private lemma iterate_layer {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) (e : ℕ) : Cover (m*p^e) mass := by
  induction e with
  | zero => simpa using hc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend (Nat.mul_pos h0 (pow_pos hl.1 _)) (dvd_mul_of_dvd_left hd _) ih hl

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (292 + 8*p) ≤ 800*m) : Cover (m * p^a) := by
  obtain ⟨A,hsub,hsm,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  obtain ⟨B,hsmB,hB,hS,hV⟩ := cover_mul_prime_pow_sym hsm hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, hsmB, ?_, ?_⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [hS, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV

private def pairs : List (ℕ × ℕ) := [(29,31),(29,37),(29,41),(29,43),(31,37),(31,41),(31,43),(37,41)]

private def base45 : List ℕ := [1,3,5,9,15,45]
private def initial (w z : ℕ) : List ℕ :=
  (base45 ++ base45.map (w * ·) ++ base45.map (z * ·) ++ [1,3,5,9,15].map (w*z * ·)).reverse
private def layer45 (w z : ℕ) : List ℕ :=
  ((base45.map (w^2 * ·) ++ [1,3,5,9,15].map (w^2*z * ·)) ++ [45*w*z]).insertionSort (· ≤ ·)

private def hit (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any fun L => decide (L.1 ≤ t ∧ t ≤ L.2)

private def test (w z : ℕ) : Bool :=
  let v := initial w z
  let ivs := subsetSumIvs v
  decide (v.Nodup ∧ (∀ d ∈ v, 45*w*z % d = 0 ∧ d < 45*w*z) ∧ 800*(45*w*z) ≤ 1000*v.sum ∧
    (∃ L ∈ ivs, L.1 ≤ 146 ∧ v.sum-146 ≤ L.2)) &&
    ((List.range 19).all fun i => hit ivs (8*i+5)) &&
    ((List.range 12).all fun i => decide (w = 31 ∧ z = 43 ∧ 12*i+6 = 42) || hit ivs (12*i+6)) &&
    decide (1 ≤ w ∧ (layer45 w z).Nodup ∧
      (∀ d ∈ layer45 w z, (45*w*z % d ≠ 0 ∨ d = 45*w*z) ∧ (45*w*z*w) % d = 0 ∧ d < 45*w*z*w) ∧
      grow (layer45 w z) (800*(45*w*z)/1000) = true ∧
      800*(45*w*z*w) ≤ 1000*((layer45 w z).sum+(800*(45*w*z)/1000))) &&
    decide (1 ≤ z ∧ (layer45 z w).Nodup ∧
      (∀ d ∈ layer45 z w, (45*w*z % d ≠ 0 ∨ d = 45*w*z) ∧ (45*w*z*z) % d = 0 ∧ d < 45*w*z*z) ∧
      grow (layer45 z w) (800*(45*w*z)/1000) = true ∧
      800*(45*w*z*z) ≤ 1000*((layer45 z w).sum+(800*(45*w*z)/1000)))

set_option maxHeartbeats 7000000 in
private lemma table : pairs.all (fun t => test t.1 t.2) = true := by decide +kernel

private lemma hit_valid {v : List ℕ} (hn : v.Nodup) {t : ℕ} (h : hit (subsetSumIvs v) t = true) :
    ∃ T ⊆ v.toFinset, ∑ d ∈ T, d = t := by
  obtain ⟨L,hL,ht⟩ := List.any_eq_true.mp h
  have hl := of_decide_eq_true ht
  exact validIvs_subsetSumIvs v hn L hL _ hl.1 hl.2

set_option maxHeartbeats 2000000 in
private lemma pair_cover {w z c e : ℕ} (h : (w,z) ∈ pairs) (hc : 1 ≤ c) (he : 1 ≤ e) :
    Cover (45*w^c*z^e) ∧
    ∀ d, d < 146 → d % 12 = 6 → (w = 31 → z = 43 → d ≠ 42) →
      ∃ T ⊆ (45*w*z).properDivisors, ∑ x ∈ T, x = d := by
  have hh := List.all_eq_true.mp table _ h
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨hn,hseed,hm,⟨L,hL,h1,h2⟩⟩,h8⟩,h12⟩,hw⟩,hz⟩ := hh
  have hsub : (initial w z).toFinset ⊆ (45*w*z).properDivisors := by
    intro d hd
    obtain ⟨hdv,hlt⟩ := hseed d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have init : Cover (45*w*z) := by
    refine ⟨_,hsub,?_,?_,?_⟩
    · intro x hx
      have hv := List.all_eq_true.mp h8 ((x+2)/8) (List.mem_range.mpr (by omega))
      obtain ⟨T,hT,ht⟩ := hit_valid hn hv
      exact ⟨T,hT,by omega,by omega⟩
    · rw [List.sum_toFinset _ hn]; simpa using hm
    · rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun',id_eq]
      exact fun t ht ht' => validIvs_subsetSumIvs _ hn _ hL t (by omega) (by omega)
  constructor
  · have lw : Layer (45*w*z) w (layer45 w z) := hw
    have lz : Layer (45*w*z) z (layer45 z w) := hz
    have hw0 := hw.1
    have hz0 := hz.1
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le he
    have hpos : 0 < 45*w*z := by positivity
    have cw := iterate_layer hpos dvd_rfl init lw c
    convert iterate_layer (Nat.mul_pos hpos (pow_pos hw0 _)) (dvd_mul_right _ _) cw lz e using 1
    ring
  intro d hd hmod h42
  have hv := List.all_eq_true.mp h12 (d/12) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, show 12*(d/12)+6 = d by omega] at hv
  obtain ⟨T,hT,ht⟩ := hit_valid hn (hv.resolve_left (fun h => h42 h.1 h.2.1 h.2.2))
  exact ⟨T,hT.trans hsub,ht⟩

private lemma abounds {w z p q r s t c e i j k l u W Z P Q R S T : ℕ}
    (hab : 2*(45*w^c*z^e*p^i*q^j*r^k*s^l*t^u) < 78*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t u)
    (hw0 : W ≤ w) (hz0 : Z ≤ z) (hp0 : P ≤ p) (hq0 : Q ≤ q) (hr0 : R ≤ r) (hs0 : S ≤ s) (ht0 : T ≤ t)
    (hW : 2 ≤ W) (hZ : 2 ≤ Z) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hR : 2 ≤ R) (hS : 2 ≤ S) (hT : 2 ≤ T)
    (hmax : 78*W*Z*P*Q*R*S*T ≤ 2*(45*(W-1)*(Z-1)*(P-1)*(Q-1)*(R-1)*(S-1)*(T-1))) : False := by
  have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_rfl : (78:ℕ) ≤ 78)
      (sigmaPE_mul_sub_lt_of_le hW hw0 c).le)
      (sigmaPE_mul_sub_lt_of_le hZ hz0 e).le)
      (sigmaPE_mul_sub_lt_of_le hP hp0 i).le)
      (sigmaPE_mul_sub_lt_of_le hQ hq0 j).le)
      (sigmaPE_mul_sub_lt_of_le hR hr0 k).le)
      (sigmaPE_mul_sub_lt_of_le hS hs0 l).le)
      (sigmaPE_mul_sub_lt_of_le hT ht0 u).le
  let D := 45*(W-1)*(Z-1)*(P-1)*(Q-1)*(R-1)*(S-1)*(T-1)
  have hd : 0 < D := by
    dsimp only [D]
    repeat' first | apply Nat.mul_pos | omega
  have hav : 78*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t u*D ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u*(78*W*Z*P*Q*R*S*T) := by
    dsimp only [D]
    convert Nat.mul_le_mul_left 45 ub using 1 <;> ring
  exact (Nat.mul_lt_mul_of_pos_right hab hd).not_ge
    (hav.trans ((Nat.mul_le_mul_left _ hmax).trans_eq (by dsimp only [D]; ring)))

private lemma next37 {u : ℕ} (h : u.Prime) (hu : 31 < u) : 37 ≤ u := by
  by_contra! hh
  interval_cases u <;> revert h <;> decide

private lemma next41 {u : ℕ} (h : u.Prime) (hu : 37 < u) : 41 ≤ u := by
  by_contra! hh
  interval_cases u <;> revert h <;> decide

private lemma next47 {u : ℕ} (h : u.Prime) (hu : 43 < u) : 47 ≤ u := by
  by_contra! hh
  interval_cases u <;> revert h <;> decide

private lemma next53 {u : ℕ} (h : u.Prime) (hu : 47 < u) : 53 ≤ u := by
  by_contra! hh
  interval_cases u <;> revert h <;> decide

private lemma next59 {u : ℕ} (h : u.Prime) (hu : 53 < u) : 59 ≤ u := by
  by_contra! hh
  interval_cases u <;> revert h <;> decide

private lemma next67 {u : ℕ} (h : u.Prime) (hu : 61 < u) : 67 ≤ u := by
  by_contra! hh
  interval_cases u <;> revert h <;> decide

private lemma next71 {u : ℕ} (h : u.Prime) (hu : 67 < u) : 71 ≤ u := by
  by_contra! hh
  interval_cases u <;> revert h <;> decide

private lemma next31 {u : ℕ} (h : u.Prime) (hu : 29 < u) : 31 ≤ u := by
  by_contra! hh
  interval_cases u; revert h; decide

private lemma next43 {u : ℕ} (h : u.Prime) (hu : 41 < u) : 43 ≤ u := by
  by_contra! hh
  interval_cases u; revert h; decide

private lemma next61 {u : ℕ} (h : u.Prime) (hu : 59 < u) : 61 ≤ u := by
  by_contra! hh
  interval_cases u; revert h; decide

set_option maxHeartbeats 1700000 in
private lemma pick_pairs {w z p q r s t c e i j k l u : ℕ}
    (hw : w.Prime) (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hw0 : 29 ≤ w) (hwz : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hab : 2*(45*w^c*z^e*p^i*q^j*r^k*s^l*t^u) < 78*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t u) :
    (w,z) ∈ pairs ∧ (w = 31 → z = 43 → p = 47 ∧ q = 53) := by
  have hz0 := next31 hz (by omega)
  have hz1 : z < 47 := by
    by_contra! hb
    have h1 := next53 hp (by omega)
    have h2 := next59 hq (by omega)
    have h3 := next61 hr (by omega)
    have h4 := next67 hs (by omega)
    have h5 := next71 ht (by omega)
    exact abounds hab (by omega : 29 ≤ w) (by omega : 47 ≤ z) (by omega : 53 ≤ p)
      (by omega : 59 ≤ q) (by omega : 61 ≤ r) (by omega : 67 ≤ s)
      (by omega : 71 ≤ t)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrule : 37 ≤ w → z < 43 := by
    intro hw'
    by_contra! hb
    have h1 := next47 hp (by omega)
    have h2 := next53 hq (by omega)
    have h3 := next59 hr (by omega)
    have h4 := next61 hs (by omega)
    have h5 := next67 ht (by omega)
    exact abounds hab (by omega : 37 ≤ w) (by omega : 43 ≤ z) (by omega : 47 ≤ p)
      (by omega : 53 ≤ q) (by omega : 59 ≤ r) (by omega : 61 ≤ s)
      (by omega : 67 ≤ t)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  constructor
  · have hw1 : w < 41 := by
      by_contra! h
      have hh := next43 hz (by omega)
      exact hh.not_gt (hrule (by omega))
    have hw' : w = 29 ∨ w = 31 ∨ w = 37 := by
      have h41 := next41 hw
      have h31 := next31 hw
      have h37 := next37 hw
      omega
    have hz' : z = 31 ∨ z = 37 ∨ z = 41 ∨ z = 43 := by
      have h37 := next37 hz
      have h41 := next41 hz
      have h43 := next43 hz
      have h47 := next47 hz
      omega
    simp [pairs]
    omega
  intro hw' hz'
  have hp0 := next47 hp (by omega)
  have hq0 := next53 hq (by omega)
  have hp' : p = 47 := by
    by_contra h
    have h1 := next53 hp (by omega)
    have h2 := next59 hq (by omega)
    have h3 := next61 hr (by omega)
    have h4 := next67 hs (by omega)
    have h5 := next71 ht (by omega)
    exact abounds hab (by omega : 31 ≤ w) (by omega : 43 ≤ z) (by omega : 53 ≤ p)
      (by omega : 59 ≤ q) (by omega : 61 ≤ r) (by omega : 67 ≤ s)
      (by omega : 71 ≤ t)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hp',?_⟩
  by_contra h
  have h2 := next59 hq (by omega)
  have h3 := next61 hr (by omega)
  have h4 := next67 hs (by omega)
  have h5 := next71 ht (by omega)
  exact abounds hab (by omega : 31 ≤ w) (by omega : 43 ≤ z) (by omega : 47 ≤ p)
      (by omega : 59 ≤ q) (by omega : 61 ≤ r) (by omega : 67 ≤ s)
      (by omega : 71 ≤ t)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 2300000 in
private lemma limits {w z p q r s t c e i j k l u : ℕ}
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hw0 : 29 ≤ w) (hwz : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hu : 1 ≤ u)
    (hsize : 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u < 10^21) :
    c < 7 ∧ e < 7 ∧ i < 7 ∧ j < 7 ∧ p < 2000 ∧ q < 5500 ∧ r < 30000 ∧ s < 720000 ∧ t < 8200000000 := by
  have hz0 := next31 hz (by omega)
  have hp0 := next37 hp (by omega)
  have hq0 := next41 hq (by omega)
  have hr0 := next43 hr (by omega)
  have hs0 := next47 hs (by omega)
  have ht0 := next53 ht (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! hh
    suffices 45*29^7*31^1*37^1*41^1*43^1*47^1*53^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 45*29^1*31^7*37^1*41^1*43^1*47^1*53^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 45*29^1*31^1*37^7*41^1*43^1*47^1*53^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 45*29^1*31^1*37^1*41^7*43^1*47^1*53^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 45*29^1*31^1*2000^1*2000^1*2000^1*2000^1*2000^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 45*29^1*31^1*37^1*5500^1*5500^1*5500^1*5500^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 45*29^1*31^1*37^1*41^1*30000^1*30000^1*30000^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 45*29^1*31^1*37^1*41^1*43^1*720000^1*720000^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 45*29^1*31^1*37^1*41^1*43^1*47^1*8200000000^1 ≤ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u by omega
    gcongr <;> omega

set_option maxHeartbeats 4500000 in
private lemma table42 : exps.all (fun c => exps.all fun e => exps.all fun i => exps.all fun j =>
    let m := 45*31^c*43^e*47^i*53^j
    let S := 78*sigmaPE 31 c*sigmaPE 43 e*sigmaPE 47 i*sigmaPE 53 j
    decide (10^21 ≤ m) || impossible m S 42) = true := by decide +kernel

private lemma gap42 {c e i j x y : ℕ} (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hc1 : c < 7) (he1 : e < 7) (hi1 : i < 7) (hj1 : j < 7) (hx : 0 < x)
    (hs : 45*31^c*43^e*47^i*53^j*x < 10^21)
    (heq : 2*(45*31^c*43^e*47^i*53^j)*x + 42 =
      78*sigmaPE 31 c*sigmaPE 43 e*sigmaPE 47 i*sigmaPE 53 j*y) : False := by
  have c1 := List.all_eq_true.mp table42 c (exp_mem hc hc1)
  have c2 := List.all_eq_true.mp c1 e (exp_mem he he1)
  have c3 := List.all_eq_true.mp c2 i (exp_mem hi hi1)
  have c4 := List.all_eq_true.mp c3 j (exp_mem hj hj1)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at c4
  exact imp_false hs heq (c4.resolve_left ((Nat.le_mul_of_pos_right _ hx).trans_lt hs).not_ge)

private lemma six_mod {w z p q r s t c e i j k l u : ℕ}
    (hw : w.Prime) (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hw0 : 29 ≤ w) (hwz : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hu : 1 ≤ u)
    (hsize : 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u < 10^21) (d : ℕ)
    (heq : 2*(45*w^c*z^e*p^i*q^j*r^k*s^l*t^u) + d = 78*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t u) : d % 12 = 6 := by
  have h0 : Weight 45 78 (45*29) 45 := by unfold Weight; decide
  have h1 := h0.next hw (by decide : 3 ≤ 29) (by omega) hc (by decide)
  have h2 := h1.next hz (by decide : 3 ≤ 29) (by omega) he (by decide)
  have h3 := h2.next hp (by decide : 3 ≤ 29) (by omega) hi (by decide)
  have h4 := h3.next hq (by decide : 3 ≤ 29) (by omega) hj (by decide)
  have h5 := h4.next hr (by decide : 3 ≤ 29) (by omega) hk (by decide)
  have h6 := h5.next hs (by decide : 3 ≤ 29) (by omega) hl (by decide)
  have h7 := h6.next ht (by decide : 3 ≤ 29) (by omega) hu (by decide)
  have h4sum : 4 ∣ 78*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t u := by
    by_contra h
    exact hsize.not_ge (le_trans (by decide) (h7.2 h))
  have h3sum : 3 ∣ 78*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t u := by
    iterate 7 apply dvd_mul_of_dvd_left
    decide
  have h3n : 3 ∣ 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u := by
    iterate 7 apply dvd_mul_of_dvd_left
    decide
  have ho : Odd (45*w^c*z^e*p^i*q^j*r^k*s^l*t^u) := by
    iterate 7 apply Odd.mul
    · decide
    · exact (hw.odd_of_ne_two (by omega)).pow
    · exact (hz.odd_of_ne_two (by omega)).pow
    · exact (hp.odd_of_ne_two (by omega)).pow
    · exact (hq.odd_of_ne_two (by omega)).pow
    · exact (hr.odd_of_ne_two (by omega)).pow
    · exact (hs.odd_of_ne_two (by omega)).pow
    · exact (ht.odd_of_ne_two (by omega)).pow
  obtain ⟨a,ha⟩ := ho
  omega

private lemma core : DivisorSum 45 78 := by
  simpa [sigmaPE] using core_sum 1 0

set_option maxHeartbeats 2400000 in
private lemma once {n : ℕ} {w z p q r s t c e i j k l u : ℕ}
    (hw : w.Prime) (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hw0 : 29 ≤ w) (hwz : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hu : 1 ≤ u)
    (hn : n = 45*w^c*z^e*p^i*q^j*r^k*s^l*t^u) (hsize : n < 10^21)
    (hwrd : n.Weird) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  rw [hn] at hsize
  obtain ⟨hc1,he1,hi1,hj1,hp1,hq1,hr1,hs1,ht1⟩ := limits hz hp hq hr hs ht hw0 hwz hzp hpq hqr hrs hst hc he hi hj hk hl hu hsize
  have hz0 := next31 hz (by omega)
  have hp0 := next37 hp (by omega)
  have hq0 := next41 hq (by omega)
  have hr0 := next43 hr (by omega)
  have hs0 := next47 hs (by omega)
  have ht0 := next53 ht (by omega)
  have dw {v : ℕ} (hv : v.Prime) (hh : 5 < v) : ¬v ∣ 45 := by
    change ¬v ∣ 3^2*5^1
    apply not_dvd_extend 1 hv _ (by decide) hh
    intro h
    exact (show 3 < v by omega).not_ge (Nat.le_of_dvd (by decide) (hv.dvd_of_dvd_pow h))
  have dz {v : ℕ} (hv : v.Prime) (hh : w < v) := not_dvd_extend c hv (dw hv (by omega)) hw.pos hh
  have dp {v : ℕ} (hv : v.Prime) (hh : z < v) := not_dvd_extend e hv (dz hv (by omega)) hz.pos hh
  have dq {v : ℕ} (hv : v.Prime) (hh : p < v) := not_dvd_extend i hv (dp hv (by omega)) hp.pos hh
  have dr {v : ℕ} (hv : v.Prime) (hh : q < v) := not_dvd_extend j hv (dq hv (by omega)) hq.pos hh
  have ds {v : ℕ} (hv : v.Prime) (hh : r < v) := not_dvd_extend k hv (dr hv (by omega)) hr.pos hh
  have dt {v : ℕ} (hv : v.Prime) (hh : s < v) := not_dvd_extend l hv (ds hv (by omega)) hs.pos hh
  have v1 := core.extend hw (dw hw (by omega)) c
  have v2 := v1.extend hz (dz hz (by omega)) e
  have v3 := v2.extend hp (dp hp (by omega)) i
  have v4 := v3.extend hq (dq hq (by omega)) j
  have v5 := v4.extend hr (dr hr (by omega)) k
  have v6 := v5.extend hs (ds hs (by omega)) l
  have v7 := v6.extend ht (dt ht (by omega)) u
  let P := 45*w^c*z^e*p^i*q^j*r^k*s^l
  let S := 78*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l
  have hP : 0 < P := by unfold P; positivity
  have hd' := divisors_deficient (show n = P*t^u from hn) hP
    (ht.one_lt.trans_le (Nat.le_self_pow (by omega : u ≠ 0) t)) hd
  have hdef : S < 2*P := hd' dvd_rfl v6
  have hnpos : 0 < n := by rw [hn]; positivity
  have hsum : (∑ d ∈ n.divisors, d) = S*sigmaPE t u := by rw [hn]; exact v7
  have hab' : 2*n < S*sigmaPE t u := by
    rw [← hsum,← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    have ha : n < ∑ d ∈ n.properDivisors, d := hwrd.1
    omega
  have hab := hab'
  rw [hn] at hab
  obtain ⟨hpairs,hforced⟩ := pick_pairs hw hz hp hq hr hs ht hw0 hwz hzp hpq hqr hrs hst hab
  obtain ⟨a0,sm⟩ := pair_cover hpairs hc he
  have hm0 : 45*29^1*31^1 ≤ 45*w^c*z^e := by gcongr <;> omega
  have a1 := lift_cover i a0 hp (dp hp (by omega)) (by omega)
  have hm1 := Nat.mul_le_mul hm0 (hp0.trans (Nat.le_self_pow (by omega : i ≠ 0) p))
  have a2 := lift_cover j a1 hq (dq hq (by omega)) (by omega)
  have hm2 := Nat.mul_le_mul hm1 (hq0.trans (Nat.le_self_pow (by omega : j ≠ 0) q))
  have a3 := lift_cover k a2 hr (dr hr (by omega)) (by omega)
  have hm3 := Nat.mul_le_mul hm2 (hr0.trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have a4 := lift_cover l a3 hs (ds hs (by omega)) (by omega)
  have hm4 := Nat.mul_le_mul hm3 (hs0.trans (Nat.le_self_pow (by omega : l ≠ 0) s))
  have a5 := lift_cover u a4 ht (dt ht (by omega)) (by omega)
  obtain ⟨A,hA,_,hB,hiv⟩ := a5
  rw [← hn] at hA hB
  have hrat : S*sigmaPE t u*52 ≤ 106*n := by
    have h := Nat.mul_le_mul hdef.le (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 53) ht0 u).le
    rw [show n = P*t^u from hn]
    convert h using 1 <;> ring
  let d := S*sigmaPE t u - 2*n
  have heq : 2*n+d = S*sigmaPE t u := Nat.add_sub_of_le hab'.le
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
    by_cases h : 146 ≤ d
    · obtain ⟨T,hT,ht⟩ := hiv d h (by omega)
      exact ⟨T,hT.trans hA,ht⟩
    rw [hn] at heq
    have hmod := six_mod hw hz hp hq hr hs ht hw0 hwz hzp hpq hqr hrs hst hc he hi hj hk hl hu hsize d heq
    have h42 : w = 31 → z = 43 → d ≠ 42 := by
      intro hw' hz' hd'
      obtain ⟨hp',hq'⟩ := hforced hw' hz'
      dsimp only [S] at heq
      rw [hw',hz',hp',hq',hd'] at heq
      rw [hw',hz',hp',hq'] at hsize
      refine gap42 (x := r^k*s^l*t^u) (y := sigmaPE r k*sigmaPE s l*sigmaPE t u)
        hc he hi hj hc1 he1 hi1 hj1 (by positivity) ?_ ?_
      · simpa only [mul_assoc] using hsize
      · simpa only [mul_assoc] using heq
    obtain ⟨T,hT,ht⟩ := sm d (by omega) hmod h42
    have hm : 45*w*z ∣ n := by
      rw [hn]
      iterate 5 apply dvd_mul_of_dvd_left
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self _ (by omega))) (dvd_pow_self _ (by omega))
    refine ⟨T,?_,ht⟩
    intro x hx
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hT hx)
    exact Nat.mem_properDivisors.mpr ⟨hx1.trans hm,hx2.trans_le (Nat.le_of_dvd hnpos hm)⟩
  exact hwrd.2 (pseudoperfect_of_complement hnpos (by rw [hsum]; exact hab') hT (by rw [hsum]; exact ht))

end Once

end OddNineCutoffTwentyFive

open OddNineCutoffTwentyFive

set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro ⟨_,h31,h2931,h2937,h2943,h4143,h4149⟩ xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hwrd hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨v,m⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨x,a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨h3,rfl,_,heq⟩
  rcases h5 with ⟨h5,rfl,ha,_⟩
  have hm : 2 = m := heq rfl
  subst m
  rcases ys with _ | ⟨⟨w,c⟩, _ | ⟨⟨z,e⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨⟨t,u⟩, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  obtain ⟨hw25,_,hw,_,hc,hwz,_,hz,_,he,hzp,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,hst,_,ht,_,hu,_⟩ := hys
  change 25 ≤ w at hw25
  change w+2 ≤ z at hwz
  change z+2 ≤ p at hzp
  change p+2 ≤ q at hpq
  change q+2 ≤ r at hqr
  change r+2 ≤ s at hrs
  change s+2 ≤ t at hst
  change w.Prime at hw
  change z.Prime at hz
  change p.Prime at hp
  change q.Prime at hq
  change r.Prime at hr
  change s.Prime at hs
  change t.Prime at ht
  change 0 < c at hc
  change 0 < e at he
  change 0 < i at hi
  change 0 < j at hj
  change 0 < k at hk
  change 0 < l at hl
  change 0 < u at hu
  change 1 ≤ a at ha
  have hw0 : 29 ≤ w := by
    by_contra! hh
    interval_cases w <;> revert hw <;> decide
  have hn : n = 3^2*5^a*w^c*z^e*p^i*q^j*r^k*s^l*t^u := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  by_cases ha2 : 2 ≤ a
  swap
  · have ha1 : a = 1 := by omega
    rw [ha1] at hn
    exact Once.once hw hz hp hq hr hs ht hw0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hc he hi hj hk hl hu hn hnmax hwrd hdef
  by_cases hw31 : 31 ≤ w
  ·
    apply h31 [(3,2),(5,a)] [(w,c),(z,e),(p,i),(q,j),(r,k),(s,l),(t,u)] _ hgood hnmax hwrd hdef
    refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ .nil)),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,hw,hw.odd_of_ne_two (by omega),hc,
      by omega,by omega,hz,hz.odd_of_ne_two (by omega),he,
      by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
      by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
      by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
      by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,
      by omega,by omega,ht,ht.odd_of_ne_two (by omega),hu,trivial⟩
  have hw29 : w = 29 := by have h := Once.next31 hw; omega
  subst w
  by_cases hz31 : z = 31
  · subst z
    apply h2931 [(3,2),(5,a),(29,c),(31,e)] [(p,i),(q,j),(r,k),(s,l),(t,u)] _ hgood hnmax hwrd hdef
    refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ (.cons ⟨hw,rfl,hc,by simp⟩ (.cons ⟨hz,rfl,he,by simp⟩ .nil)))),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
      by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
      by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
      by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,
      by omega,by omega,ht,ht.odd_of_ne_two (by omega),hu,trivial⟩
  by_cases hz37 : z = 37
  · subst z
    apply h2937 [(3,2),(5,a),(29,c),(37,e)] [(p,i),(q,j),(r,k),(s,l),(t,u)] _ hgood hnmax hwrd hdef
    refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ (.cons ⟨hw,rfl,hc,by simp⟩ (.cons ⟨hz,rfl,he,by simp⟩ .nil)))),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
      by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
      by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
      by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,
      by omega,by omega,ht,ht.odd_of_ne_two (by omega),hu,trivial⟩
  have hz41 : 41 ≤ z := by
    have h1 := Once.next37 hz
    have h2 := Once.next41 hz
    omega
  have hbranch : c = 2 → z = 41 ∧ p = 47 := by
    intro hc2
    by_cases hz43 : 43 ≤ z
    · exfalso
      apply h2943 [(3,2),(5,a),(29,c)] [(z,e),(p,i),(q,j),(r,k),(s,l),(t,u)] _ hgood hnmax hwrd hdef
      refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ (.cons ⟨hw,rfl,hc2.ge,fun _ => hc2.symm⟩ .nil))),?_,rfl⟩
      simp only [List.foldr]
      exact ⟨by omega,by omega,hz,hz.odd_of_ne_two (by omega),he,
        by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
        by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
        by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
        by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,
        by omega,by omega,ht,ht.odd_of_ne_two (by omega),hu,trivial⟩
    have hz' : z = 41 := by have h := Once.next43 hz; omega
    subst z
    by_cases hp43 : p = 43
    · subst p
      exfalso
      apply h4143 [(3,2),(5,a),(29,c),(41,e),(43,i)] [(q,j),(r,k),(s,l),(t,u)] _ hgood hnmax hwrd hdef
      refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ (.cons ⟨hw,rfl,hc2.ge,fun _ => hc2.symm⟩ (.cons ⟨hz,rfl,he,by simp⟩ (.cons ⟨hp,rfl,hi,by simp⟩ .nil))))),?_,rfl⟩
      simp only [List.foldr]
      exact ⟨by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
        by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
        by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,
        by omega,by omega,ht,ht.odd_of_ne_two (by omega),hu,trivial⟩
    by_cases hp49 : 49 ≤ p
    · exfalso
      apply h4149 [(3,2),(5,a),(29,c),(41,e)] [(p,i),(q,j),(r,k),(s,l),(t,u)] _ hgood hnmax hwrd hdef
      refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ (.cons ⟨hw,rfl,hc2.ge,fun _ => hc2.symm⟩ (.cons ⟨hz,rfl,he,by simp⟩ .nil)))),?_,rfl⟩
      simp only [List.foldr]
      exact ⟨by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
        by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
        by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
        by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,
        by omega,by omega,ht,ht.odd_of_ne_two (by omega),hu,trivial⟩
    have hp47 : p = 47 := by
      have h47 := Once.next47 hp
      have h53 := Once.next53 hp
      omega
    exact ⟨rfl,hp47⟩
  exact main_step ha2 hc hz41 he hbranch hz hp hq hr hs ht (by omega) (by omega) (by omega) (by omega)
    (by omega) hi hj hk hl hu hn hnmax hwrd hdef

