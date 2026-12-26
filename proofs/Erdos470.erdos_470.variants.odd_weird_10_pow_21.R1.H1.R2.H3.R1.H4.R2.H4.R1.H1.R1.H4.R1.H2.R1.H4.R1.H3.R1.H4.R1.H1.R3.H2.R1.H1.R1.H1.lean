import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1

-- Cover a central interval on 45*v*w and grow it through fresh divisor
-- layers. All multiples of six near zero are represented. With 25 dividing
-- n, a short modular sieve treats the remaining gaps instead. A deficient
-- proper divisor and AM–GM bound the prefix before the largest prime.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddNineNineteen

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
private def Dense (A : Finset ℕ) : Prop :=
  ∀ x : ℕ, x < 68 → ∃ T ⊆ A, x ≤ ∑ d ∈ T, d ∧ ∑ d ∈ T, d ≤ x+5

private lemma Dense.mono {A B : Finset ℕ} (h : Dense A) (hi : A ⊆ B) : Dense B := by
  intro x hx
  obtain ⟨T,ht,hv⟩ := h x hx
  exact ⟨T,ht.trans hi,hv⟩

private lemma dense {A : Finset ℕ} {S : ℕ} (ht : Dense A)
    (hs : ∑ d ∈ A, d = S) (hS : 136 ≤ S)
    (hc : ∀ t, 68 ≤ t → t ≤ S-68 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    {x : ℕ} (hx : x < S) : ∃ T ⊆ A, x ≤ ∑ d ∈ T, d ∧ ∑ d ∈ T, d ≤ x+5 := by
  by_cases h : x < 68
  · exact ht x h
  by_cases h' : x ≤ S-68
  · obtain ⟨T,hT,he⟩ := hc x (by omega) h'
    exact ⟨T,hT,by omega,by omega⟩
  by_cases h'' : S ≤ x+5
  · exact ⟨A,Finset.Subset.rfl,by omega,by omega⟩
  obtain ⟨T,hT,h1,h2⟩ := ht (S-x-5) (by omega)
  have he := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  refine ⟨A \ T, Finset.sdiff_subset, ?_, ?_⟩ <;> omega

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {p : ℕ}
    (hsmall : Dense A) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 136 + 6*p ≤ (∑ d ∈ A, d))
    (hcov : ∀ t, 68 ≤ t → t ≤ (∑ d ∈ A, d) - 68 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ, Dense B ∧
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, 68 ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - 68 → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 136 ≤ S := by omega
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
    have h2L_k : 136 ≤ Sk := le_trans h2L hSk_ge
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
      let q := min Sk ((t - 68) / p)
      obtain ⟨T2,hT2,h1,h2,h3⟩ : ∃ T ⊆ Bk, q ≤ (∑ d ∈ T, d)+5 ∧ (∑ d ∈ T, d) ≤ q ∧ (q = Sk → (∑ d ∈ T, d) = Sk) := by
        by_cases h : q < 5
        · exact ⟨∅,Finset.empty_subset _,by simp; omega,by simp,by omega⟩
        by_cases h' : q = Sk
        · exact ⟨Bk,Finset.Subset.rfl,by rw [h',hBk_sum]; omega,by rw [h',hBk_sum],fun _ => hBk_sum⟩
        have hq : q ≤ Sk := min_le_left _ _
        obtain ⟨T,hT,hlo,hhi⟩ := dense hBtiny hBk_sum h2L_k hBk_cov (show q-5 < Sk by omega)
        have he := Nat.sub_add_cancel (show 5 ≤ q by omega)
        exact ⟨T,hT,by omega,hhi.trans he.le,fun hq => (h' hq).elim⟩
      let y := ∑ d ∈ T2, d
      change q ≤ y+5 at h1
      change y ≤ q at h2
      have hpq : p*y ≤ t-68 := (Nat.mul_le_mul_left p (h2.trans (min_le_right _ _))).trans (Nat.mul_div_le _ _)
      have hu : t - p*y ≤ S-68 := by
        by_cases h : Sk ≤ (t-68)/p
        · have hq : q = Sk := min_eq_left h
          have : y = Sk := h3 hq
          rw [this]; omega
        have hq : q = (t-68)/p := min_eq_right (by omega)
        have h3 := Nat.mul_le_mul_left p h1
        rw [mul_add,hq] at h3
        have h4 := Nat.div_add_mod (t-68) p
        have h5 := Nat.mod_lt (t-68) (by omega : 0 < p)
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
    ∀ t, 68 ≤ t → t ≤ (∑ d ∈ A, d) - 68 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 135 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 68 ≤ t → t ≤ ys.sum - 68 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 68 ≤ t → t ≤ (ds ++ ys).sum - 68 →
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
    by_cases hle : t ≤ ys.sum - 68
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
    (hcop : ¬p ∣ m) (hsize : 1000 * (136 + 6*p) ≤ 800*m) : Cover (m * p^a) := by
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

private def pairs : List (ℕ × ℕ) := [(19,23),(19,29),(19,31),(19,37),(19,41),(19,43),(19,47),(19,53),(19,59),(19,61),(19,67),(19,71),(19,73),(19,79),(19,83),(19,89),(19,97),(19,101),(19,103),(19,107),(19,109),(19,113),(23,29),(23,31),(23,37),(23,41),(23,43),(23,47),(23,53),(23,59),(23,61)]
private def base45 : List ℕ := [1,3,5,9,15,45]
private def initial (w z : ℕ) : List ℕ :=
  (base45 ++ base45.map (w * ·) ++ base45.map (z * ·) ++ [1,3,5,9,15].map (w*z * ·)).reverse
private def layer45 (w z : ℕ) : List ℕ :=
  ((base45.map (w^2 * ·) ++ [1,3,5,9,15].map (w^2*z * ·)) ++ [45*w*z]).insertionSort (· ≤ ·)

private def layer5 (w z : ℕ) : List ℕ :=
  ([25,75,225] ++ [25,75,225].map (w * ·) ++ [25,75,225].map (z * ·) ++
    [25,45,75].map (w*z * ·)).insertionSort (· ≤ ·)

private def hit (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any fun L => decide (L.1 ≤ t ∧ t ≤ L.2)

private def test (w z : ℕ) : Bool :=
  let v := initial w z
  let ivs := subsetSumIvs v
  decide (v.Nodup ∧ (∀ d ∈ v, 45*w*z % d = 0 ∧ d < 45*w*z) ∧ 800*(45*w*z) ≤ 1000*v.sum ∧
    (∃ L ∈ ivs, L.1 ≤ 68 ∧ v.sum-68 ≤ L.2)) &&
    ((List.range 13).all fun i => hit ivs (6*i)) &&
    decide ((layer5 w z).Nodup ∧
      (∀ d ∈ layer5 w z, (45*w*z % d ≠ 0 ∨ d = 45*w*z) ∧ (45*w*z*5) % d = 0 ∧ d < 45*w*z*5) ∧
      grow (layer5 w z) (800*(45*w*z)/1000) = true ∧
      800*(45*w*z*5) ≤ 1000*((layer5 w z).sum+(800*(45*w*z)/1000))) &&
    decide (1 ≤ w ∧ (layer45 w z).Nodup ∧
      (∀ d ∈ layer45 w z, (45*w*z % d ≠ 0 ∨ d = 45*w*z) ∧ (45*w*z*w) % d = 0 ∧ d < 45*w*z*w) ∧
      grow (layer45 w z) (800*(45*w*z)/1000) = true ∧
      800*(45*w*z*w) ≤ 1000*((layer45 w z).sum+(800*(45*w*z)/1000))) &&
    decide (1 ≤ z ∧ (layer45 z w).Nodup ∧
      (∀ d ∈ layer45 z w, (45*w*z % d ≠ 0 ∨ d = 45*w*z) ∧ (45*w*z*z) % d = 0 ∧ d < 45*w*z*z) ∧
      grow (layer45 z w) (800*(45*w*z)/1000) = true ∧
      800*(45*w*z*z) ≤ 1000*((layer45 z w).sum+(800*(45*w*z)/1000)))

set_option maxHeartbeats 30000000 in
private lemma table : pairs.all (fun t => test t.1 t.2) = true := by decide +kernel

private lemma hit_valid {v : List ℕ} (hn : v.Nodup) {t : ℕ} (h : hit (subsetSumIvs v) t = true) :
    ∃ T ⊆ v.toFinset, ∑ d ∈ T, d = t := by
  obtain ⟨L,hL,ht⟩ := List.any_eq_true.mp h
  have hl := of_decide_eq_true ht
  exact validIvs_subsetSumIvs v hn L hL _ hl.1 hl.2

set_option maxHeartbeats 2000000 in
private lemma pair_cover {a w z c e : ℕ} (ha : 1 ≤ a) (h : (w,z) ∈ pairs) (hc : 1 ≤ c) (he : 1 ≤ e) :
    Cover (3^2*5^a*w^c*z^e) ∧
    ∀ d, d < 68 → 6 ∣ d →
      ∃ T ⊆ (45*w*z).properDivisors, ∑ x ∈ T, x = d := by
  have hh := List.all_eq_true.mp table _ h
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨hn,hseed,hm,⟨L,hL,h1,h2⟩⟩,h6⟩,h5⟩,hw⟩,hz⟩ := hh
  have hsub : (initial w z).toFinset ⊆ (45*w*z).properDivisors := by
    intro d hd
    obtain ⟨hdv,hlt⟩ := hseed d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have init : Cover (45*w*z) := by
    refine ⟨_,hsub,?_,?_,?_⟩
    · intro x hx
      have hv := List.all_eq_true.mp h6 ((x+5)/6) (List.mem_range.mpr (by omega))
      obtain ⟨T,hT,ht⟩ := hit_valid hn hv
      exact ⟨T,hT,by omega,by omega⟩
    · rw [List.sum_toFinset _ hn]; simpa using hm
    · rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun',id_eq]
      exact fun t ht ht' => validIvs_subsetSumIvs _ hn _ hL t (by omega) (by omega)
  constructor
  · have l5 : Layer (45*w*z) 5 (layer5 w z) := ⟨by decide,h5⟩
    have lw : Layer (45*w*z) w (layer45 w z) := hw
    have lz : Layer (45*w*z) z (layer45 z w) := hz
    have hw0 := hw.1
    have hz0 := hz.1
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le he
    have hpos : 0 < 45*w*z := by positivity
    have c5 := iterate_layer hpos dvd_rfl init l5 a
    have cw := iterate_layer (by positivity) (dvd_mul_right _ _) c5 lw c
    convert iterate_layer (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) cw lz e using 1
    ring
  intro d hd hmod
  obtain ⟨u,rfl⟩ := hmod
  have hv := List.all_eq_true.mp h6 u (List.mem_range.mpr (by omega))
  obtain ⟨T,hT,ht⟩ := hit_valid hn hv
  exact ⟨T,hT.trans hsub,ht⟩

private def smallPrimes := 9699690
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (23 ≤ p ∧ p.gcd smallPrimes = 1)

private def exps := (List.range 8).map (· + 1)

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def impossible (m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S))

private def nextP (z m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*z^4) || impossible m S d ||
    (decide (10^21 ≤ m*750^4) && (candidates 750).all fun p =>
      decide (p ≤ z ∨ 10^21 ≤ m*p^4) ||
        exps.all fun i => impossible (m*p^i) (S*sigmaPE p i) d)

private def checkZ (v w c m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*w^5) || impossible m S d ||
    (decide (10^21 ≤ m*410^5) && (candidates 410).all fun z =>
      decide (z < w+2 ∨ 10^21 ≤ m*z^5 ∨
        (v = 23 ∧ ((w = 29 ∧ c = 2 ∧ 39 ≤ z) ∨ (w = 31 ∧ 43 ≤ z)))) ||
        exps.all fun e => nextP z (m*z^e) (S*sigmaPE z e) d)

private def checkW (v m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*23^6 ∨ d % Nat.gcd (2*m) S ≠ 0) ||
    (candidates 125).all fun w =>
      decide (10^21 ≤ m*w^6 ∨ (v = 23 ∧ w ≠ 29 ∧ w ≠ 31)) ||
        exps.all fun c => checkZ v w c (m*w^c) (S*sigmaPE w c) d

set_option maxHeartbeats 24000000 in
private lemma core_ok : [19,23].all (fun v => ((List.range 14).map (· + 2)).all (fun a =>
    exps.all fun b => [2,7,11,22].all
      (checkW v (3^2*5^a*v^b) (13*sigmaPE 5 a*sigmaPE v b)))) = true := by
  decide +kernel


private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 23 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 19) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19 )
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 23 ≤ p) :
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

private lemma exp_mem {a : ℕ} (ha : 1 ≤ a) (ha' : a < 9) : a ∈ exps :=
  List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩

private lemma cut {m x y k t : ℕ} (h : m*x < 10^21) (hx : y^k ≤ x) (hc : 10^21 ≤ m*t^k) : y < t := by
  by_contra! hn
  exact h.not_ge (hc.trans (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hn k).trans hx)))

private lemma no_gap {a b v w z p q r s c e i j k l d : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (ha1 : a < 16) (hb1 : b < 9)
    (hw : w.Prime) (hz : z.Prime) (hw0 : 23 ≤ w) (hwz : w+2 ≤ z)
    (hw1 : w < 125) (hv : v ∈ ([19,23] : List ℕ))
    (hbranch : v = 23 → (w = 29 ∧ (c = 2 → z < 39)) ∨ (w = 31 ∧ z < 43)) (hp : p.Prime) (hi1 : i < 9)
    (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc1 : c < 9) (he1 : e < 9)
    (hd : d ∈ ([2,7,11,22] : List ℕ)) (hsize : 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21)
    (heq : 2*(3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l)+d =
      13*sigmaPE 5 a*sigmaPE v b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) : False := by
  let m := 3^2*5^a*v^b
  let S := 13*sigmaPE 5 a*sigmaPE v b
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
  have ca := List.all_eq_true.mp (List.all_eq_true.mp core_ok v hv) a (List.mem_map.mpr ⟨a-2,List.mem_range.mpr (by omega),by omega⟩)
  have cb := List.all_eq_true.mp ca b (exp_mem hb hb1)
  have c2 := List.all_eq_true.mp cb d hd
  simp only [checkW, Bool.or_eq_true, decide_eq_true_eq] at c2
  have c3 := c2.resolve_left (not_or.mpr ⟨hw6'.not_ge,not_not_intro (gcd_eq eq1)⟩)
  have cw := List.all_eq_true.mp c3 w (candidate_mem hw1 hw hw0)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cw
  have hW : ¬(v = 23 ∧ w ≠ 29 ∧ w ≠ 31) := by grind
  have c4 := List.all_eq_true.mp (cw.resolve_left (not_or.mpr ⟨hw6.not_ge,hW⟩)) c (exp_mem hc hc1)
  simp only [checkZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c4
  have c5 := c4.resolve_left (not_or.mpr ⟨((Nat.mul_le_mul_left M ((Nat.pow_le_pow_left (by omega : w ≤ z) 5).trans hz5)).trans_lt hb2).not_ge,
    imp_false hb2 eq2⟩)
  have cz := List.all_eq_true.mp c5.2 z (candidate_mem (cut hb2 hz5 c5.1) hz (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cz
  have hZ : ¬(v = 23 ∧ ((w = 29 ∧ c = 2 ∧ 39 ≤ z) ∨ (w = 31 ∧ 43 ≤ z))) := by grind
  have c6 := List.all_eq_true.mp (cz.resolve_left (not_or.mpr ⟨hwz.not_gt,not_or.mpr
    ⟨((Nat.mul_le_mul_left M hz5).trans_lt hb2).not_ge,hZ⟩⟩)) e (exp_mem he he1)
  have hp4 : p^4 ≤ p^i*q^j*r^k*s^l := by
    rw [show p^4 = p^1*p^1*p^1*p^1 by ring]
    gcongr <;> omega
  simp only [nextP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c6
  have c7 := c6.resolve_left (not_or.mpr ⟨((Nat.mul_le_mul_left P ((Nat.pow_le_pow_left hzp.le 4).trans hp4)).trans_lt hb3).not_ge,
    imp_false hb3 eq3⟩)
  have cp := List.all_eq_true.mp c7.2 p (candidate_mem (cut hb3 hp4 c7.1) hp (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cp
  have c8 := List.all_eq_true.mp (cp.resolve_left (not_or.mpr ⟨hzp.not_ge,
    ((Nat.mul_le_mul_left P hp4).trans_lt hb3).not_ge⟩)) i (exp_mem hi hi1)
  exact imp_false (m := P*p^i) (S := T*sigmaPE p i) (x := q^j*r^k*s^l) (y := sigmaPE q j*sigmaPE r k*sigmaPE s l)
    (by simpa only [mul_assoc] using hb3) (by simpa only [mul_assoc] using eq3) c8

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

private lemma core_sum {v : ℕ} (hv : v.Prime) (hv0 : 19 ≤ v) (a b : ℕ) : DivisorSum (3^2*5^a*v^b) (13*sigmaPE 5 a*sigmaPE v b) := by
  let L : List (ℕ × ℕ) := [(3,2),(5,a),(v,b)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl <;> dsimp only <;> first | exact hv | decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L]; omega)
  simpa only [DivisorSum, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc, pow_one, show sigmaPE 3 2 = 13 by decide] using hsig

private lemma DivisorSum.extend {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) (e : ℕ) : DivisorSum (m*p^e) (S*sigmaPE p e) := by
  unfold DivisorSum at *
  rw [sum_divisors_mul_coprime ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e),
    sum_divisors_prime_pow_eq_sigmaPE hp, h]

private lemma core_coprime {v p : ℕ} (hv0 : 19 ≤ v) (hp : p.Prime) (hp0 : v < p) (a b : ℕ) :
    ¬p ∣ 3^2*5^a*v^b := by
  apply not_dvd_extend b hp _ (by omega) hp0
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

private lemma amgm4 (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (u v : ℕ) : 4*(u*v) ≤ (u+v)^2 := by
    zify
    nlinarith [sq_nonneg ((u : ℤ) - v)]
  calc
    _ = 4^2 * (4*(a*b) * (4*(c*d))) := by ring
    _ ≤ 4^2 * ((a+b)^2 * (c+d)^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*((a+b)*(c+d)))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair _ _) _
    _ = _ := by ring

-- Any too short prefix would already be abundant, by AM–GM on the
-- four triple products obtained from p*q*r*s by omitting one factor.
private lemma prefix_lower {v w z p q r : ℕ}
    (hv : v.Prime) (hw : w.Prime) (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv0 : 19 ≤ v) (hv1 : v ≤ 23) (hw0 : 23 ≤ w) (hvw : v < w) (hwz : w+2 ≤ z)
    (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r)
    (hdef : ∀ ⦃A : ℕ⦄, DivisorSum (45*v*w*(z*p*q*r)) A → A < 2*(45*v*w*(z*p*q*r))) :
    100000000000 ≤ 45*v*w*(z*p*q*r) := by
  by_cases hw40 : 41 ≤ w
  · apply le_trans (by decide : 100000000000 ≤ 45*19*41*(43*45*47*49))
    gcongr <;> omega
  let L : List (ℕ × ℕ) := [(3,2),(5,1),(v,1),(w,1),(z,1),(p,1),(q,1),(r,1)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;>
      first | exact hv | exact hw | exact hz | exact hp | exact hq | exact hr | decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L]; omega)
  simp only [L,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one,
    show sigmaPE 3 2 = 13 by decide,show ∀ p, sigmaPE p 1 = p+1 by intro t; simp [sigmaPE,add_comm],
    ← mul_assoc] at hsig
  let x := z*p*q*r
  let y := (z+1)*(p+1)*(q+1)*(r+1)
  have h1 : 78*((v+1)*(w+1)*y) < 90*(v*w*x) := by
    have hh : DivisorSum (45*v*w*(z*p*q*r)) (78*((v+1)*(w+1)*y)) := by
      simp only [DivisorSum,y,← mul_assoc]
      exact hsig
    convert hdef hh using 1
    dsimp only [x]; ring
  have h2 : 24*41*(v*w*y) ≤ 23*40*((v+1)*(w+1)*y) := by
    have h := Nat.mul_le_mul_right y (Nat.mul_le_mul (show 24*v ≤ 23*(v+1) by omega)
      (show 41*w ≤ 40*(w+1) by omega))
    convert h using 1 <;> ring
  have h3 : 76752*y < 82800*x := by
    apply Nat.lt_of_mul_lt_mul_left (a := v*w)
    rw [mul_left_comm, mul_left_comm (v*w) 82800]
    omega
  have := hz.pos
  have := hp.pos
  have := hq.pos
  have := hr.pos
  have hpos : 0 < x := by dsimp only [x]; positivity
  let t := z*p*q + z*p*r + z*q*r + p*q*r
  have ht : 256*x^3 ≤ t^4 := by
    change 256*x^3 ≤ (z*p*q + z*p*r + z*q*r + p*q*r)^4
    convert amgm4 (z*p*q) (z*p*r) (z*q*r) (p*q*r) using 1
    dsimp only [x]; ring
  have hsum : x+t ≤ (z+1)*(p+1)*(q+1)*(r+1) := by
    dsimp only [x,t]
    ring_nf
    omega
  have ht' : 76752*t ≤ 6048*x := by
    change x+t ≤ y at hsum
    omega
  have h : 76752^4*256 ≤ 6048^4*x := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 3)
    calc
      _ = 76752^4*(256*x^3) := by rw [mul_assoc]
      _ ≤ 76752^4*t^4 := Nat.mul_le_mul_left _ ht
      _ = (76752*t)^4 := by rw [mul_pow]
      _ ≤ (6048*x)^4 := Nat.pow_le_pow_left ht' 4
      _ = _ := by ring
  apply le_trans _ (Nat.mul_le_mul_right x (Nat.mul_le_mul (Nat.mul_le_mul_left 45 hv0) hw0))
  omega

set_option maxHeartbeats 1500000 in
private lemma aux_bounds {a b v w z p q r s c e i j k l : ℕ}
    (hv0 : 19 ≤ v) (ha : 2 ≤ a) (hb : 1 ≤ b) (hw0 : 23 ≤ w) (hz0 : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    a < 16 ∧ b < 9 ∧ c < 9 ∧ e < 9 ∧ i < 9 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! hh
    suffices 3^2*5^16*19^1*23^1*23^1*23^1*23^1*23^1*23^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*19^9*23^1*23^1*23^1*23^1*23^1*23^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*19^1*23^9*23^1*23^1*23^1*23^1*23^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*19^1*23^1*23^9*23^1*23^1*23^1*23^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^2*19^1*23^1*23^1*23^9*23^1*23^1*23^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

private def shortList (v : ℕ) : List ℕ := [3*v,v,75,45,25,15,9,5,3,1]

private lemma short_valid {v n d : ℕ} (hv : v ∈ ([19,23] : List ℕ)) (hcore : 225*v ∣ n)
    (hn : 225*v ≤ n) (hd : d < 68) (hrep : d ∉ ([2,7,11,22] : List ℕ)) :
    ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have ck : [19,23].all (fun u => decide ((shortList u).Nodup ∧
      (∀ x ∈ shortList u, 225*u % x = 0 ∧ x < 225*u)) &&
      (List.range 68).all fun i => decide (i ∈ ([2,7,11,22] : List ℕ)) ||
        hit (subsetSumIvs (shortList u)) i) = true := by decide +kernel
  have h := List.all_eq_true.mp ck v hv
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := List.all_eq_true.mp h.2 d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
  obtain ⟨T,hT,ht⟩ := hit_valid h.1.1 (hh.resolve_left hrep)
  refine ⟨T,?_,ht⟩
  intro x hx
  have hx' := h.1.2 x (List.mem_toFinset.mp (hT hx))
  exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hx'.1).trans hcore,hx'.2.trans_le hn⟩

set_option maxHeartbeats 1500000 in
private lemma tail_bounds {a b v w z p q r s c e i j k l : ℕ}
    (hv0 : 19 ≤ v) (ha : 1 ≤ a) (hb : 1 ≤ b) (hw0 : 23 ≤ w) (hz0 : w+2 ≤ z) (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    z < 2200 ∧ p < 6900 ∧ q < 46000 ∧ r < 2050000 := by
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hh
    suffices 3^2*5^1*19^1*23^1*2200^1*2200^1*2200^1*2200^1*2200^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^1*19^1*23^1*23^1*6900^1*6900^1*6900^1*6900^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^1*19^1*23^1*23^1*23^1*46000^1*46000^1*46000^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3^2*5^1*19^1*23^1*23^1*23^1*23^1*2050000^1*2050000^1 ≤
        3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

set_option maxHeartbeats 2000000 in
private lemma full_cover {a b v w z p q r s c e i j k l : ℕ}
    (hv : v.Prime) (hv0 : 19 ≤ v) (hv1 : v ≤ 23) (hvw : v < w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hw0 : 23 ≤ w) (hz0 : w+2 ≤ z) (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l < 10^21)
    (hw1 : w.Prime) (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) :
    ((v,w) ∈ pairs → (∀ ⦃M A : ℕ⦄, M ∣ 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k → DivisorSum M A → A < 2*M) →
      Cover (3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l)) ∧
    DivisorSum (3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k)
      (13*sigmaPE 5 a*sigmaPE v b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k) ∧
    DivisorSum (3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l)
      (13*sigmaPE 5 a*sigmaPE v b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
  obtain ⟨hz1,hp1,hq1,hr1⟩ := tail_bounds hv0 ha hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize
  have cw {u : ℕ} (hv : u.Prime) (hvu : v < u) := core_coprime hv0 hv hvu a b
  have cz {u : ℕ} (hv : u.Prime) (hv0 : w < u) := not_dvd_extend c hv (cw hv (by omega)) hw1.pos hv0
  have cp {u : ℕ} (hv : u.Prime) (hv0 : z < u) := not_dvd_extend e hv (cz hv (by omega)) hz.pos hv0
  have cq {u : ℕ} (hv : u.Prime) (hv0 : p < u) := not_dvd_extend i hv (cp hv (by omega)) hp.pos hv0
  have cr {u : ℕ} (hv : u.Prime) (hv0 : q < u) := not_dvd_extend j hv (cq hv (by omega)) hq.pos hv0
  have cs := not_dvd_extend k hs (cr hs (by omega)) hr.pos (by omega)
  have s1 := (core_sum hv hv0 a b).extend hw1 (cw hw1 (by omega)) c
  have s2 := s1.extend hz (cz hz (by omega)) e
  have s3 := s2.extend hp (cp hp (by omega)) i
  have s4 := s3.extend hq (cq hq (by omega)) j
  have s5 := s4.extend hr (cr hr (by omega)) k
  have s6 := s5.extend hs cs l
  refine ⟨?_,s5,s6⟩
  intro hpair hdef
  have hd : 45*v*w*(z*p*q*r) ∣ 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    iterate 6 refine Nat.mul_dvd_mul ?_ (dvd_pow_self _ (by omega))
    exact Nat.mul_dvd_mul (dvd_refl (3^2)) (Nat.pow_dvd_pow 5 ha)
  have hm := prefix_lower hv hw1 hz hp hq hr hv0 hv1 hw0 hvw hz0 hzp hpq hqr (fun {_} hs => hdef hd hs)
  have hvp := hv.pos
  have hwp := hw1.pos
  have hzp' := hz.pos
  have hpp := hp.pos
  have hqp := hq.pos
  have hrp := hr.pos
  have hm5 := hm.trans (Nat.le_of_dvd (by positivity) hd)
  have hs1 : s < 10000000000 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 100000000000)
    exact (Nat.mul_le_mul hm5 (Nat.le_self_pow (by omega : l ≠ 0) s)).trans_lt hsize
  have hm1 : 3^2*5^1*19^1*23^1 ≤ 3^2*5^a*v^b*w^c := by gcongr <;> omega
  have c1 := (pair_cover ha hpair hb hc).1
  have c2 := lift_cover e c1 hz (cz hz (by omega)) (by omega)
  have hm2 := Nat.mul_le_mul hm1 ((by omega : 23 ≤ z).trans (Nat.le_self_pow (by omega : e ≠ 0) z))
  have c3 := lift_cover i c2 hp (cp hp (by omega)) (by omega)
  have hm3 := Nat.mul_le_mul hm2 ((by omega : 23 ≤ p).trans (Nat.le_self_pow (by omega : i ≠ 0) p))
  have c4 := lift_cover j c3 hq (cq hq (by omega)) (by omega)
  have hm4 := Nat.mul_le_mul hm3 ((by omega : 23 ≤ q).trans (Nat.le_self_pow (by omega : j ≠ 0) q))
  have c5 := lift_cover k c4 hr (cr hr (by omega)) (by omega)
  exact lift_cover l c5 hs cs (by omega)

private lemma pair_mem {v w : ℕ} (h : v ∈ ([19,23] : List ℕ))
    (hw : w.Prime) (hvw : v < w) (hw125 : w < 125) (hw62 : v = 23 → w < 62) : (v,w) ∈ pairs := by
  have ht : [19,23].all (fun u => (List.range 125).all fun j =>
      decide ((j.Prime ∧ u < j ∧ (u = 23 → j < 62)) → (u,j) ∈ pairs)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ht v h) _
    (List.mem_range.mpr hw125)) ⟨hw,hvw,hw62⟩

set_option maxHeartbeats 1800000 in
private lemma main_step {n a b v w z p q r s c e i j k l : ℕ}
    (hv : v.Prime) (hv0 : 19 ≤ v) (hv1 : v ≤ 23) (hvw : v < w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hw0 : 23 ≤ w) (hc : 1 ≤ c) (hw1 : w.Prime) (hz : z.Prime) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hz0 : w+2 ≤ z) (hzp : z+2 ≤ p) (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hbranch : 2 ≤ a → v = 23 → (w = 29 ∧ (c = 2 → z < 39)) ∨ (w = 31 ∧ z < 43))
    (hn : n = 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l) (hsize : n < 10^21)
    (hw : n.Weird) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let P := 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k
  let S := 13*sigmaPE 5 a*sigmaPE v b*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hn' : n = P*s^l := hn
  have hvpos := hv.pos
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
  obtain ⟨cov,hS,h4⟩ := full_cover hv hv0 hv1 hvw ha hb hw0 hz0 hzp hpq hqr hrs hc he hi hj hk hl hsize hw1 hz hp hq hr hs
  have hdef : S < 2*P := hd' dvd_rfl hS
  change DivisorSum _ (S*sigmaPE s l) at h4
  rw [← hn] at h4
  have hs1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) (by omega : 23 ≤ s) l
  have hu : S*sigmaPE s l*22 ≤ 46*n := by
    rw [hn']
    have h := Nat.mul_le_mul hdef.le hs1.le
    convert h using 1 <;> ring
  have hvv : v ∈ ([19,23] : List ℕ) := by
    interval_cases v <;> first | decide | revert hv; decide
  have hb0 : 19665 ≤ n := by
    rw [hn]
    apply le_trans (by decide : 19665 ≤ 3^2*5^1*19^1*23^1*23^1*23^1*23^1*23^1*23^1)
    gcongr <;> omega
  have hab' : 2*n < S*sigmaPE s l := by
    unfold DivisorSum at h4
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at h4
    have ha' : n < ∑ d ∈ n.properDivisors, d := hw.1
    omega
  have hw2 : w < 125 := by
    by_contra! hbound
    have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_rfl : (13:ℕ) ≤ 13)
          (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 19) hv0 b).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) le_rfl a).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 125) hbound c).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 125) (by omega : 125 ≤ z) e).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 125) (by omega : 125 ≤ p) i).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 125) (by omega : 125 ≤ q) j).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 125) (by omega : 125 ≤ r) k).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 125) (by omega : 125 ≤ s) l).le
    have hi' : S*sigmaPE s l*(3^2*18*4*124^6) ≤ n*(13*19*5*125^6) := by
      rw [hn]
      dsimp only [S]
      norm_num at ub
      convert Nat.mul_le_mul_right (3^2) ub using 1 <;> ring
    omega
  have hw62 : v = 23 → w < 62 := by
    intro h23
    by_cases ha2 : 2 ≤ a
    · rcases hbranch ha2 h23 with h|h <;> omega
    have ha1 : a = 1 := by omega
    subst v a
    by_contra! hbound
    have ub := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (le_rfl : (78:ℕ) ≤ 78) (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) le_rfl b).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 62) hbound c).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 62) (by omega : 62 ≤ z) e).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 62) (by omega : 62 ≤ p) i).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 62) (by omega : 62 ≤ q) j).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 62) (by omega : 62 ≤ r) k).le)
        (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 62) (by omega : 62 ≤ s) l).le
    have hi' : S*sigmaPE s l*(45*22*61^6) ≤ n*(78*23*62^6) := by
      rw [hn]
      dsimp only [S]
      rw [show sigmaPE 5 1 = 6 by decide]
      norm_num at ub
      convert Nat.mul_le_mul_right 45 ub using 1 <;> ring
    omega
  have hpair := pair_mem hvv hw1 hvw hw2 hw62
  obtain ⟨A,hA,_,hB,hiv⟩ := cov hpair hd'
  rw [← hn] at hA hB
  let d := S*sigmaPE s l - 2*n
  have hpos : 0 < d := Nat.sub_pos_of_lt hab'
  have heq : 2*n+d = S*sigmaPE s l := Nat.add_sub_of_le hab'.le
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
    by_cases h : 68 ≤ d
    · obtain ⟨T,hT,ht⟩ := hiv d h (by unfold d; omega)
      exact ⟨T,hT.trans hA,ht⟩
    by_cases ha2 : 2 ≤ a
    swap
    · have hdv : 45*v*w ∣ n := by
        rw [hn]
        iterate 5 apply dvd_mul_of_dvd_left
        refine Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ (dvd_pow_self _ (by omega))) (dvd_pow_self _ (by omega))
        exact Nat.mul_dvd_mul (dvd_refl (3^2)) (Nat.pow_dvd_pow 5 ha)
      have hd6 : 6 ∣ d := by
        have hσ : 6 ∣ S*sigmaPE s l := by
          unfold S
          rw [show a = 1 by omega,show sigmaPE 5 1 = 6 by decide]
          iterate 7 apply dvd_mul_of_dvd_left
          decide
        have h3 : 3 ∣ n := (show 3 ∣ 45*v*w from dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _).trans hdv
        omega
      obtain ⟨T,hT,ht⟩ := (pair_cover ha hpair hb hc).2 d (by omega) hd6
      refine ⟨T,?_,ht⟩
      intro x hx
      have hx' := Nat.mem_properDivisors.mp (hT hx)
      exact Nat.mem_properDivisors.mpr ⟨hx'.1.trans hdv,hx'.2.trans_le (Nat.le_of_dvd hnpos hdv)⟩
    by_cases hrep : d ∈ ([2,7,11,22] : List ℕ)
    · obtain ⟨ha1,hb1,hc1,he1,hi1⟩ := aux_bounds hv0 ha2 hb hw0 (by omega) (by omega) (by omega)
        (by omega) (by omega) hc he hi hj hk hl hsize
      rw [hn] at heq
      exact False.elim (no_gap ha2 hb ha1 hb1 hw1 hz hw0 hz0 hw2 hvv (hbranch ha2) hp hi1
        (by omega) (by omega) (by omega) (by omega) hc he hi hj hk hl hc1 he1 hrep hsize heq)
    have hdv : 225*v ∣ n := by
      rw [hn]
      iterate 6 apply dvd_mul_of_dvd_left
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3^2)) (Nat.pow_dvd_pow 5 ha2))
        (dvd_pow_self _ (by omega))
    exact short_valid hvv hdv (Nat.le_of_dvd hnpos hdv) (by omega) hrep
  unfold DivisorSum at h4
  exact hw.2 (pseudoperfect_of_complement hnpos (by rw [h4]; exact hab') hT (by rw [h4]; exact ht))

end OddNineNineteen

open OddNineNineteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1.H1 := by
  intro ⟨h25,h33,h43,h39⟩ xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hwrd hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨v1,m⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨x,a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨h3,rfl,_,heq⟩
  rcases h5 with ⟨h5,rfl,ha,_⟩
  have hm : 2 = m := heq rfl
  subst m
  rcases ys with _ | ⟨⟨v,b⟩, _ | ⟨⟨w,c⟩, _ | ⟨⟨z,e⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  obtain ⟨hv19,_,hv,_,hb,hvw,_,hw,_,hc,hwz,_,hz,_,he,hzp,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,_⟩ := hys
  change 19 ≤ v at hv19
  change v+2 ≤ w at hvw
  change v.Prime at hv
  change 0 < b at hb
  change w+2 ≤ z at hwz
  change z+2 ≤ p at hzp
  change p+2 ≤ q at hpq
  change q+2 ≤ r at hqr
  change r+2 ≤ s at hrs
  change w.Prime at hw
  change z.Prime at hz
  change p.Prime at hp
  change q.Prime at hq
  change r.Prime at hr
  change s.Prime at hs
  change 0 < c at hc
  change 0 < e at he
  change 0 < i at hi
  change 0 < j at hj
  change 0 < k at hk
  change 0 < l at hl
  change 1 ≤ a at ha
  by_cases hv25 : 25 ≤ v
  ·
    apply h25 [(3,2),(5,a)] [(v,b),(w,c),(z,e),(p,i),(q,j),(r,k),(s,l)] _ hgood hnmax hwrd hdef
    refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha,by simp⟩ .nil)),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,hv,hv.odd_of_ne_two (by omega),hb,
      by omega,by omega,hw,hw.odd_of_ne_two (by omega),hc,
      by omega,by omega,hz,hz.odd_of_ne_two (by omega),he,
      by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
      by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
      by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
      by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,trivial⟩
  have hv23 : v ≤ 23 := by
    by_contra! h
    have : v = 24 := by omega
    subst v
    revert hv
    decide
  have hw23 : 23 ≤ w := by
    have h21 : 21 ≤ w := by omega
    by_contra! h
    interval_cases w <;> revert hw <;> decide
  have hn : n = 3^2*5^a*v^b*w^c*z^e*p^i*q^j*r^k*s^l := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  suffices hbr : 2 ≤ a → v = 23 → (w = 29 ∧ (c = 2 → z < 39)) ∨ (w = 31 ∧ z < 43) by
    exact main_step hv hv19 hv23 (by omega) ha hb hw23 hc hw hz hp hq hr hs hwz hzp hpq hqr hrs
      he hi hj hk hl hbr hn hnmax hwrd hdef
  intro ha2 hv0
  subst v
  by_cases hw33 : 33 ≤ w
  · exfalso
    apply h33 [(3,2),(5,a),(23,b)] [(w,c),(z,e),(p,i),(q,j),(r,k),(s,l)] _ hgood hnmax hwrd hdef
    refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ (.cons ⟨hv,rfl,hb,by simp⟩ .nil))),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,hw,hw.odd_of_ne_two (by omega),hc,
      by omega,by omega,hz,hz.odd_of_ne_two (by omega),he,
      by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
      by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
      by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
      by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,trivial⟩
  have hw' : w = 29 ∨ w = 31 := by
    interval_cases w <;> first | decide | revert hw; decide
  rcases hw' with h|h <;> subst w
  · refine Or.inl ⟨rfl,?_⟩
    intro heq
    subst c
    by_contra! h
    apply h39 [(3,2),(5,a),(23,b),(29,2)] [(z,e),(p,i),(q,j),(r,k),(s,l)] _ hgood hnmax hwrd hdef
    refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ (.cons ⟨hv,rfl,hb,by simp⟩ (.cons ⟨hw,rfl,le_rfl,fun _ => rfl⟩ .nil)))),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,hz,hz.odd_of_ne_two (by omega),he,
      by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
      by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
      by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
      by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,trivial⟩
  · refine Or.inr ⟨rfl,?_⟩
    by_contra! h
    apply h43 [(3,2),(5,a),(23,b),(31,c)] [(z,e),(p,i),(q,j),(r,k),(s,l)] _ hgood hnmax hwrd hdef
    refine ⟨(.cons ⟨h3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨h5,rfl,ha2,by simp⟩ (.cons ⟨hv,rfl,hb,by simp⟩ (.cons ⟨hw,rfl,hc,by simp⟩ .nil)))),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,hz,hz.odd_of_ne_two (by omega),he,
      by omega,by omega,hp,hp.odd_of_ne_two (by omega),hi,
      by omega,by omega,hq,hq.odd_of_ne_two (by omega),hj,
      by omega,by omega,hr,hr.odd_of_ne_two (by omega),hk,
      by omega,by omega,hs,hs.odd_of_ne_two (by omega),hl,trivial⟩
