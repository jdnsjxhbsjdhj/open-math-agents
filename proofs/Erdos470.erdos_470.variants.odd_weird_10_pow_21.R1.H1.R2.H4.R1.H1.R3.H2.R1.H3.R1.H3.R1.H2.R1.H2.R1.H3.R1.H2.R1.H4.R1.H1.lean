import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
open ArithmeticFunction renaming sigma → 𝓁,sigma_apply → 𝓨,isMultiplicative_sigma → 𝓩
open Bool renaming and_eq_true → 𝒩,or_eq_true → 𝒲,and_self → 𝒵,not_false → 𝒶,false_or → 𝓔,or_true → 𝓗,not_eq_true' → 𝓦,not_true → 𝓬,true_or → 𝔔
open Finset renaming sum_insert → 𝓌,sdiff_subset → 𝓚,sum_sdiff → 𝓢,mem_image → 𝓣,sum_union → 𝓵,sum_range_succ → 𝓶,sum_image → 𝓷,subset_insert → 𝓸,range → 𝓹,mul_sum → 𝓺,mem_union → 𝓻,insert_subset_insert → 𝓼,empty_subset → 𝓽,disjoint_left → 𝓾
open List renaming forall_mem_cons → 𝒜,mem_range'_1 → 𝒦,range' → 𝒬,mem_filter → 𝒱,mem_flatMap → 𝒴,mem_map → 𝒷,mem_cons_of_mem → 𝒹,all_eq_true → 𝒻,mem_cons_self → 𝒾,foldr_cons → 𝓇,contains_iff_mem → 𝓈,mem_cons → 𝓊,mem_toFinset → 𝓎,nodup_cons → 𝓑,nodup_nil → 𝓒,mem_singleton → 𝓠,any_eq_false → 𝓥,toFinset_cons → 𝓿,sum_toFinset → 𝔀,range'_append → 𝔁,range → 𝔂,prod_nil → 𝔃,prod_cons → 𝔄,not_mem_nil → 𝔅,nil_append → 𝔇,mem_singleton_self → 𝔈,mem_reverse → 𝔉,mem_range' → 𝔊,mem_append → 𝔍,map_nil → 𝔎,map_cons → 𝔏,foldr_nil → 𝔐,cons_append → 𝔑,any_eq_true → 𝔒,all_append → 𝔓
open Nat renaming mul_le_mul → 𝒞,mul_le_mul_right → 𝒢,mul_le_mul_left → 𝒥,mem_properDivisors → 𝒯,le_self_pow → 𝒰,mul_pos → 𝒳,le_mul_of_pos_right → 𝒸,pow_le_pow_left → 𝒽,not_le → 𝒿,dvd_of_mod_eq_zero → 𝓀,pow_le_pow_right → 𝓂,mul_lt_mul_of_pos_left → 𝓃,le_of_dvd → 𝓅,mul_div_cancel_left → 𝓆,mul_add → 𝓉,Deficient → 𝓋,eq_or_lt_of_le → 𝓍,self_notMem_properDivisors → 𝓏,insert_self_properDivisors → 𝓐,one_le_pow → 𝓓,lt_of_mul_lt_mul_left → 𝓖,mul_comm → 𝓘,lt_or_ge → 𝓙,le_div_iff_mul_le → 𝓛,mul_dvd_mul_left → 𝓜,gcd_dvd_right → 𝓧,mem_divisors → 𝓪,gcd_dvd_left → 𝓫,Abundant → 𝓭,sub_mul → 𝓯,dvd_sub → 𝓰,mod_lt → 𝓱


/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 6 more primes, the first at least 33. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 7, small sums other than 2, 5, 6 come from divisors of 15939) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. -/
namespace Erdos470S199A202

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
    sigmaPE p e = ∑ i ∈ 𝓹            (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, 𝓶                    , ih]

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

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (𝓁                        1) (a * b) =
      (𝓁                        1) a * (𝓁                        1) b :=
    𝓩.map_mul_of_coprime                                         h
  simpa [𝓨                             ] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← 𝓐                              hn.ne', 𝓌                 𝓏                             ]; omega
  refine ⟨hn, n.properDivisors \ T, 𝓚                  , ?_⟩
  have hsdiff := 𝓢                (f := fun d : ℕ => d) hT
  omega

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
    simp only [pushIv, 𝓠                 ] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases 𝓊.mp             hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (𝒾                  ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (𝒹                    _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases 𝓊.mp             hj with rfl | htl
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
    simp only [mergeIvsRev, 𝔍              ] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (𝒹                    _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (𝒾                  ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (𝒹                    _ hj))
      (validIvs_pushIv (hys y (𝒾                  ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (𝒹                    _ hj)) hys
        (validIvs_pushIv (hxs x (𝒾                  ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (𝒹                    _ hj))
        (validIvs_pushIv (hys y (𝒾                  ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (𝔉.mp                hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (𝓸                    x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := 𝒷.mp            hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, 𝓼                           x hT, ?_⟩
    rw [𝓌                 hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, 𝓠                 ] at hj
    subst hj
    refine ⟨∅, 𝓽                   _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := 𝓑.mp               hnd
    have hnot : x ∉ xs.toFinset := by simpa [𝓎                ] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, 𝓿                 ] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => 𝓒             
  | x :: xs, h => by
    simp only [nodupBool, 𝒩               , 𝓦                ] at h
    refine 𝓑.mpr               ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := 𝓈.mpr                     hmem
    rw [h.1] at this; cases this

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (𝔂          (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := 𝔒.mp                (𝒻.mp                hc iv hiv)
  simp only [𝒩               , decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← 𝓐                              hn.ne', 𝓌                 𝓏                             ]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases 𝓻.mp                hx with hx | hx
    · have hxA := 𝓪.mp                (hU hx)
      have h1 := 𝓅             hA hxA.1
      have h2 := 𝓅             hB hAB
      have h3 := hq.two_le
      rw [𝒯                     ]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := 𝓣.mp                hx
      have hv' := 𝒯.mp                      (hV hv)
      rw [𝒯                     ]
      exact ⟨𝓜                    q hv'.1, 𝓃                          hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [𝓾                   ]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := 𝓣.mp                hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (𝓪.mp                (hU hxU)).1)
    rw [𝓵                hdisj, 𝓷               
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), 𝓺             ]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 7) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 7 ≤ t → t + 7 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | _ => 0

private lemma rep_ok : ∀ b, b < 7 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 15939 % x = 0 ∧ x < 15939 := by decide

private lemma shift_ok : ∀ b, b < 7 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := 𝓈.mp                     hb
    have h2 := 𝒻.mp                hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 15939 ∣ B) (hB : 15939 ≤ B) (hb : b < 7) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (𝓎.mp                 hxm)
    rw [𝒯                     ]
    exact ⟨dvd_trans (𝓀                      hx'.1) hP0, by omega⟩
  · rw [𝔀                 _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 7 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 7) q
  have hml := 𝓱          (t - 7) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 7 ≤ a ∧ a ≤ 3 * q + 6 ∧
      (b < 7 → bad b = false) ∧ q * b + 7 ≤ t := by
    by_cases hbad : (t - 7) / q < 7 ∧ bad ((t - 7) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 7) / q) ≤ q * 2 := 𝒥                   q hb3
      have hqb : q * shf ((t - 7) / q) ≤ q * ((t - 7) / q) := 𝒥                   q hb2
      have hsub : q * ((t - 7) / q - shf ((t - 7) / q)) =
          q * ((t - 7) / q) - q * shf ((t - 7) / q) := Nat.mul_sub _ _ _
      exact ⟨7 + (t - 7) % q + q * shf ((t - 7) / q), (t - 7) / q - shf ((t - 7) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨7 + (t - 7) % q, (t - 7) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 7) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases 𝓙            b 7 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 7 + B) :=
        𝓃                          (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        𝒥                   q hmono
      simp only [𝓉          ] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := 𝓓              _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := 𝒳           (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := 𝒸                       A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        𝒥                   _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        𝒥                   _ hX
      rw [𝓯          , 𝓯          , mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := 𝒢                    _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact 𝒳           hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, 𝓚                  , ?_⟩
      have := 𝓢                (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1879/1000 -/

private lemma grow' {A q : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hP : PP A)
    (hr : 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q)
    (h1 : 3 * q + 13 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1879 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 14 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1879 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := 𝒥                   q hr
    have k2 : 33 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := 𝒢                    _ hlo
    have k3 : q * 15939 ≤ q * A := 𝒥                   q hA
    have e1 : q * (1879 * A) = 1879 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1879 * (A * q ^ e) = (1879 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := 𝒢                    _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := 𝒥                   _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hP : PP A)
    (hr : 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q) (hs : 4 * q + 15 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1879 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 15 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 15 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := 𝒞              hM (𝒽                   hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hP : PP A)
    (hr0 : 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 43 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 14 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := 𝓓              _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := 𝒳           hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact 𝒳           hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [𝒯                     , hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := 𝒢                    (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold 𝓋             at hBdef
  unfold 𝓭            at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓰           gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓅             (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := 𝓰           gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    𝓅             (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := 𝒥                   r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← 𝓉          ]; congr 1; omega
  have k3 : r * 14 ≤ r * g := 𝒥                   r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 13 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 15939 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 15939 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 7 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, 𝒩               , Nat.blt_eq] at h
    rcases 𝓊.mp             hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => 𝓒             
  | x :: l, h => by
    refine 𝓑.mpr               ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact 𝓒             
    | cons y ys =>
      simp only [descB, 𝒩               ] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 14) ||
    containedB [(7, S - P - 7)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1879 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1879 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [𝒩               , 𝒲              ] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [𝓎                ] at hd
    have h4 := of_decide_eq_true (𝒻.mp                hdv d hd)
    have h5 := of_decide_eq_true (𝒱.mp               hd).2
    exact 𝒯.mpr                      ⟨𝓀                      h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (𝔈                       _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (𝒯.mpr                      ⟨hd, hlt⟩)
  unfold 𝓋             at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [𝓥                ]
  intro d _ hc
  simp only [𝒩               , decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := 𝓀                      hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [𝓥                ]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [𝓊            , 𝔅               , or_false] at hd; omega
  simp only [𝒩               , decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := 𝓀                      hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (14 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 13 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 100000 lo cap num den

private def segQ (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q => (sv q || eloop rec j q cap num den 100 q (q + 1)) && segQ rec j cap num den n (q + 2)

private lemma qloop_seg (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) :
    ∀ n m q, segQ rec j cap num den n q = true →
      qloop rec j m (q + 2 * n) cap num den = true → qloop rec j (m + n) q cap num den = true
  | 0, m, q, _, h => by simpa using h
  | n + 1, m, q, hs, h => by
    simp only [segQ, 𝒩               ] at hs
    have h' := qloop_seg rec j cap num den n m (q + 2) hs.2
      (by rwa [show q + 2 + 2 * n = q + 2 * (n + 1) by ring])
    rw [show m + (n + 1) = (m + n) + 1 by ring, qloop, h', hs.1]
    simp

private lemma seg_one1 {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den q : ℕ}
    (h : eloop rec j q cap num den 100 q (q + 1) = true) : segQ rec j cap num den 1 q = true := by
  simp [segQ, h]

private lemma eloop_cons {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j q cap num den n pw s : ℕ}
    (h1 : (gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) = true)
    (h2 : eloop rec j q cap num den n (pw * q) (1 + q * s) = true) :
    eloop rec j q cap num den (n + 1) pw s = true := by
  rw [eloop, h1, h2]
  simp

private lemma rec_ok {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 lo cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB]; exact h

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := 𝒰               hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := 𝒽                   (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (𝒰               he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := 𝒞              k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 15939 ≤ A → 15939 ∣ A → 43 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 14 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := 𝓓              _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (𝒸                       A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm hho hab hdef

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := 𝓃                          K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact 𝒥                   S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← 𝓉          , Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, 𝒲              , 𝒩               , decide_eq_true_eq, 𝓦                ] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := 𝓂                    hr hfF
      omega
    · rcases 𝓍                  hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 13 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := 𝒰               hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (𝓛                     hd0).mpr (by omega)
  unfold leafD at hok
  simp only [𝒲              , 𝒩               , decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := 𝒥                   3 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← 𝓉          , show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := 𝒳           (by omega) hd0
  rcases 𝓙            f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := 𝓈.mp                     hb
      have h2 := 𝒻.mp                hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [𝒲              , decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := 𝓱          S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := 𝒢                    d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [𝓘            d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [𝓘            d r, 𝓉          , Nat.mul_one]; omega
      have := 𝓖                         c1
      have := 𝓖                         c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 15939 ≤ A) (hP0 : 15939 ∣ A) (hP : PP A)
    (hr0 : 1879 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 33 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := 𝒰               hf.ne' r
  have hNpos : 0 < A * r ^ f := 𝒳           hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [𝒯                     ]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := 𝒥                   A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold 𝓋             at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold 𝓭            at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := 𝒳           hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [𝒯                     ]
      have k1 : r ^ 2 ≤ r ^ f := 𝓂                    (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact 𝒥                   r hr2
      refine ⟨𝓜                    A (dvd_pow_self r (by omega)), ?_⟩
      have := 𝒥                   A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold 𝓋             at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 15939 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 15939 ≤ A * r ^ f := le_trans hA (𝒸                       A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 7 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 15939 ≤ A → 15939 ∣ A → 33 ≤ lo → 43 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [𝓆                       _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, 𝓆                       _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (𝒽                   (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (𝒰               (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := 𝒥                   (A * q ^ e) hM2
      have := 𝒳           hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 15939 ≤ A * q ^ e := le_trans hA (𝒸                       A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [𝒲              , 𝒩               , decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (𝓫                _ _) (𝓧                 _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, 𝓆                       _ (𝒳           hApos hpos), 𝓛                     hpos,
          𝓘           ]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, 𝒲              , 𝒩               , decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := 𝓂                    hq.pos hee
          have c2 := 𝒞              c1 hqk
          omega
        · rcases 𝓍                  hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hq'q h
        simp only [qloop, 𝒲              , 𝒩               , decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := 𝒽                   hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact 𝒞              (𝒰               he.ne' q) hqk
          omega
        · rcases 𝓍                  hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd hqlo h

/- The link: n = 3^2 * 7^e * 11^e * 23^e times 6 further primes, the first at least 33. -/

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 2 * 7 ^ b1 * 11 ^ b2 * 23 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 7 b1 * sigmaPE 11 b2 * sigmaPE 23 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 7 ^ b1 * 11 ^ b2) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 15939 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (15939 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 7 ^ b1 * 11 ^ b2 * 23 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : 15939 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (15939 : ℕ) = 3 ^ 2 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 23 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b1 _b2 _b3 q : ℕ) : Bool :=
  (q == 37) ||
  ((q == 47) ||
  ((b1 == 1 && decide (61 ≤ q)) ||
  ((decide (2 ≤ b1) && decide (61 ≤ q)))))

private def caseOK (b1 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 q ||
  (decide (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)))) ||
  gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e)

private def qsR (b1 b2 b3 lo cnt : ℕ) : Bool :=
  (𝒬           lo cnt 2).all (fun q => smallDiv q || (𝒬           1 5).all (fun e => caseOK b1 b2 b3 q e))

private def qsOK (b1 b2 b3 : ℕ) : Bool := qsR b1 b2 b3 33 297

private def boxOK (b1 b2 b3 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 * 2938330395 < 10 ^ 21) || decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3) ||
    (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 2), (7, b1), (11, b2), (23, b3)] && qsOK b1 b2 b3)

private def baseB (b1 b2 b3 : ℕ) : Bool := baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 2), (7, b1), (11, b2), (23, b3)]

private lemma box_of {b1 b2 b3 : ℕ} (hb : baseB b1 b2 b3 = true) (hq : qsOK b1 b2 b3 = true) : boxOK b1 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, 𝒵            , 𝓗           ]

private lemma qs_split {b1 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 lo a = true) (h2 : qsR b1 b2 b3 (lo + 2 * a) c = true) : qsR b1 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← 𝔁                 , 𝔓              , h1, h2, 𝒵            ]

private lemma caseOK_of {b1 b2 b3 q e : ℕ} (h : gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true) : caseOK b1 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, 𝓗           ]

private def X0 : PLift (boxOK 1 1 1 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 1 2 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 1 3 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 1 4 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 1 1 5 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 1 1 6 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 1 2 1 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 1 2 2 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 1 2 3 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 1 2 4 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 1 2 5 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 1 3 1 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 1 3 2 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 1 3 3 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 1 3 4 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 1 4 1 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 1 4 2 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 1 4 3 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 1 4 4 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 1 5 1 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 1 5 2 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 1 5 3 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 1 6 1 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 1 6 2 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 1 7 1 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 1 8 1 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 2 1 1 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 2 1 2 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 2 1 3 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 2 1 4 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 2 1 5 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 2 2 1 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 2 2 2 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 2 2 3 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 2 2 4 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 2 3 1 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 2 3 2 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 2 3 3 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 2 3 4 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 2 4 1 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 2 4 2 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 2 4 3 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 2 5 1 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 2 5 2 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 2 6 1 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 2 7 1 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 3 1 1 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 3 1 2 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 3 1 3 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 3 1 4 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 3 1 5 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 3 2 1 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 3 2 2 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 3 2 3 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 3 2 4 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 3 3 1 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 3 3 2 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 3 3 3 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 3 4 1 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 3 4 2 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 3 5 1 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 3 5 2 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 3 6 1 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 4 1 1 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 4 1 2 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 4 1 3 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 4 1 4 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 4 2 1 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 4 2 2 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 4 2 3 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 4 3 1 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 4 3 2 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 4 4 1 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 4 4 2 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 4 5 1 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 5 1 1 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 5 1 2 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 5 1 3 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 5 2 1 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 5 2 2 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 5 2 3 = true) := ⟨by decide +kernel⟩
private def X81 : PLift (boxOK 5 3 1 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 5 3 2 = true) := ⟨by decide +kernel⟩
private def X83 : PLift (boxOK 5 4 1 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 6 1 1 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 6 1 2 = true) := ⟨by decide +kernel⟩
private def X86 : PLift (boxOK 6 1 3 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 6 2 1 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 6 2 2 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 6 3 1 = true) := ⟨by decide +kernel⟩
private def X90 : PLift (boxOK 7 1 1 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 7 1 2 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 7 2 1 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 7 3 1 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 8 1 1 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 8 1 2 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 8 2 1 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 9 1 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3] => boxOK b1 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3] => decide (PF b1 b2 b3 * 2938330395 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 ≤ SF b1 b2 b3)
  | _ => false

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 1, 5], [1, 1, 6], [1, 2, 1], [1, 2, 2], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 3, 1], [1, 3, 2], [1, 3, 3], [1, 3, 4], [1, 4, 1], [1, 4, 2], [1, 4, 3], [1, 4, 4], [1, 5, 1], [1, 5, 2], [1, 5, 3], [1, 6, 1], [1, 6, 2], [1, 7, 1], [1, 8, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  𝒜.mpr                    ⟨X0.down, 𝒜.mpr                    ⟨X1.down, 𝒜.mpr                    ⟨X2.down, 𝒜.mpr                    ⟨X3.down, 𝒜.mpr                    ⟨X4.down, 𝒜.mpr                    ⟨X5.down, 𝒜.mpr                    ⟨X6.down, 𝒜.mpr                    ⟨X7.down, 𝒜.mpr                    ⟨X8.down, 𝒜.mpr                    ⟨X9.down, 𝒜.mpr                    ⟨X10.down, 𝒜.mpr                    ⟨X11.down, 𝒜.mpr                    ⟨X12.down, 𝒜.mpr                    ⟨X13.down, 𝒜.mpr                    ⟨X14.down, 𝒜.mpr                    ⟨X15.down, 𝒜.mpr                    ⟨X16.down, 𝒜.mpr                    ⟨X17.down, 𝒜.mpr                    ⟨X18.down, 𝒜.mpr                    ⟨X19.down, 𝒜.mpr                    ⟨X20.down, 𝒜.mpr                    ⟨X21.down, 𝒜.mpr                    ⟨X22.down, 𝒜.mpr                    ⟨X23.down, 𝒜.mpr                    ⟨X24.down, 𝒜.mpr                    ⟨X25.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (𝒬           1 8).flatMap (fun b2 => (𝒬           1 6).map (fun b3 => [1, b2, b3]))

private lemma cover1 : (allB1).filter liveP = liveL0 := by decide +kernel

private lemma boxv1 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 1 b2 b3 < 2 * PF 1 b2 b3) (hs : PF 1 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 1 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 1 9 1 ≤ PF 1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 1 9 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 1 1 7 ≤ PF 1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 1 1 7 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [1, b2, b3] ∈ allB1 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [1, b2, b3] ∈ liveL0 := by
    rw [← cover1]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC0 _ hlv

private def liveL1 : List (List ℕ) :=
  [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 1, 5], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 2, 4], [2, 3, 1], [2, 3, 2], [2, 3, 3], [2, 3, 4], [2, 4, 1], [2, 4, 2], [2, 4, 3], [2, 5, 1], [2, 5, 2], [2, 6, 1], [2, 7, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  𝒜.mpr                    ⟨X26.down, 𝒜.mpr                    ⟨X27.down, 𝒜.mpr                    ⟨X28.down, 𝒜.mpr                    ⟨X29.down, 𝒜.mpr                    ⟨X30.down, 𝒜.mpr                    ⟨X31.down, 𝒜.mpr                    ⟨X32.down, 𝒜.mpr                    ⟨X33.down, 𝒜.mpr                    ⟨X34.down, 𝒜.mpr                    ⟨X35.down, 𝒜.mpr                    ⟨X36.down, 𝒜.mpr                    ⟨X37.down, 𝒜.mpr                    ⟨X38.down, 𝒜.mpr                    ⟨X39.down, 𝒜.mpr                    ⟨X40.down, 𝒜.mpr                    ⟨X41.down, 𝒜.mpr                    ⟨X42.down, 𝒜.mpr                    ⟨X43.down, 𝒜.mpr                    ⟨X44.down, 𝒜.mpr                    ⟨X45.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (𝒬           1 7).flatMap (fun b2 => (𝒬           1 5).map (fun b3 => [2, b2, b3]))

private lemma cover2 : (allB2).filter liveP = liveL1 := by decide +kernel

private lemma boxv2 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 2 b2 b3 < 2 * PF 2 b2 b3) (hs : PF 2 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 2 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 2 8 1 ≤ PF 2 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 8 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 2 1 6 ≤ PF 2 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 2 1 6 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [2, b2, b3] ∈ allB2 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [2, b2, b3] ∈ liveL1 := by
    rw [← cover2]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC1 _ hlv

private def liveL2 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 4, 1], [3, 4, 2], [3, 5, 1], [3, 5, 2], [3, 6, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  𝒜.mpr                    ⟨X46.down, 𝒜.mpr                    ⟨X47.down, 𝒜.mpr                    ⟨X48.down, 𝒜.mpr                    ⟨X49.down, 𝒜.mpr                    ⟨X50.down, 𝒜.mpr                    ⟨X51.down, 𝒜.mpr                    ⟨X52.down, 𝒜.mpr                    ⟨X53.down, 𝒜.mpr                    ⟨X54.down, 𝒜.mpr                    ⟨X55.down, 𝒜.mpr                    ⟨X56.down, 𝒜.mpr                    ⟨X57.down, 𝒜.mpr                    ⟨X58.down, 𝒜.mpr                    ⟨X59.down, 𝒜.mpr                    ⟨X60.down, 𝒜.mpr                    ⟨X61.down, 𝒜.mpr                    ⟨X62.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (𝒬           1 6).flatMap (fun b2 => (𝒬           1 5).map (fun b3 => [3, b2, b3]))

private lemma cover3 : (allB3).filter liveP = liveL2 := by decide +kernel

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 7 1 ≤ PF 3 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 7 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 3 1 6 ≤ PF 3 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 3 1 6 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL2 := by
    rw [← cover3]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC2 _ hlv

private def liveL3 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 3, 1], [4, 3, 2], [4, 4, 1], [4, 4, 2], [4, 5, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  𝒜.mpr                    ⟨X63.down, 𝒜.mpr                    ⟨X64.down, 𝒜.mpr                    ⟨X65.down, 𝒜.mpr                    ⟨X66.down, 𝒜.mpr                    ⟨X67.down, 𝒜.mpr                    ⟨X68.down, 𝒜.mpr                    ⟨X69.down, 𝒜.mpr                    ⟨X70.down, 𝒜.mpr                    ⟨X71.down, 𝒜.mpr                    ⟨X72.down, 𝒜.mpr                    ⟨X73.down, 𝒜.mpr                    ⟨X74.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (𝒬           1 5).flatMap (fun b2 => (𝒬           1 4).map (fun b3 => [4, b2, b3]))

private lemma cover4 : (allB4).filter liveP = liveL3 := by decide +kernel

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 6 1 ≤ PF 4 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 6 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 1 5 ≤ PF 4 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 4 1 5 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL3 := by
    rw [← cover4]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC3 _ hlv

private def liveL4 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 3, 1], [5, 3, 2], [5, 4, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  𝒜.mpr                    ⟨X75.down, 𝒜.mpr                    ⟨X76.down, 𝒜.mpr                    ⟨X77.down, 𝒜.mpr                    ⟨X78.down, 𝒜.mpr                    ⟨X79.down, 𝒜.mpr                    ⟨X80.down, 𝒜.mpr                    ⟨X81.down, 𝒜.mpr                    ⟨X82.down, 𝒜.mpr                    ⟨X83.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (𝒬           1 4).flatMap (fun b2 => (𝒬           1 3).map (fun b3 => [5, b2, b3]))

private lemma cover5 : (allB5).filter liveP = liveL4 := by decide +kernel

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 5 5 1 ≤ PF 5 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 5 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 5 1 4 ≤ PF 5 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 5 1 4 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL4 := by
    rw [← cover5]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC4 _ hlv

private def liveL5 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 2, 1], [6, 2, 2], [6, 3, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  𝒜.mpr                    ⟨X84.down, 𝒜.mpr                    ⟨X85.down, 𝒜.mpr                    ⟨X86.down, 𝒜.mpr                    ⟨X87.down, 𝒜.mpr                    ⟨X88.down, 𝒜.mpr                    ⟨X89.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (𝒬           1 3).flatMap (fun b2 => (𝒬           1 3).map (fun b3 => [6, b2, b3]))

private lemma cover6 : (allB6).filter liveP = liveL5 := by decide +kernel

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 4 1 ≤ PF 6 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 4 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 1 4 ≤ PF 6 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 6 1 4 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL5 := by
    rw [← cover6]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC5 _ hlv

private def liveL6 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 2, 1], [7, 3, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  𝒜.mpr                    ⟨X90.down, 𝒜.mpr                    ⟨X91.down, 𝒜.mpr                    ⟨X92.down, 𝒜.mpr                    ⟨X93.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (𝒬           1 3).flatMap (fun b2 => (𝒬           1 2).map (fun b3 => [7, b2, b3]))

private lemma cover7 : (allB7).filter liveP = liveL6 := by decide +kernel

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 7 4 1 ≤ PF 7 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 4 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 7 1 3 ≤ PF 7 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 7 1 3 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL6 := by
    rw [← cover7]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC6 _ hlv

private def liveL7 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 2, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  𝒜.mpr                    ⟨X94.down, 𝒜.mpr                    ⟨X95.down, 𝒜.mpr                    ⟨X96.down, fun _ h => nomatch h⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (𝒬           1 2).flatMap (fun b2 => (𝒬           1 2).map (fun b3 => [8, b2, b3]))

private lemma cover8 : (allB8).filter liveP = liveL7 := by decide +kernel

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 3 1 ≤ PF 8 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 3 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 1 3 ≤ PF 8 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 8 1 3 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL7 := by
    rw [← cover8]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC7 _ hlv

private def liveL8 : List (List ℕ) :=
  [[9, 1, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  𝒜.mpr                    ⟨X97.down, fun _ h => nomatch h⟩

private def allB9 : List (List ℕ) :=
  (𝒬           1 1).flatMap (fun b2 => (𝒬           1 1).map (fun b3 => [9, b2, b3]))

private lemma cover9 : (allB9).filter liveP = liveL8 := by decide +kernel

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 2938330395 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 9 2 1 ≤ PF 9 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 2 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 9 1 2 ≤ PF 9 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 9 1 2 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := 𝒴.mpr                ⟨b2, 𝒦.mpr                 ⟨hb2, by omega⟩, 𝒷.mpr            ⟨b3, 𝒦.mpr                 ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL8 := by
    rw [← cover9]
    refine 𝒱.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒿.mpr          hna), 𝒶             , 𝒵            ]
  exact LC8 _ hlv

private lemma box_all {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hs : PF b1 b2 b3 * 2938330395 < 10 ^ 21) : boxOK b1 b2 b3 = true := by
  have u1 : b1 ≤ 9 := by
    by_contra hc
    have k1 : PF 10 1 1 ≤ PF b1 b2 b3 := by unfold PF; gcongr <;> omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 * 2938330395 := by norm_num [PF]
    have k3 := 𝒢                    2938330395 k1
    omega
  rcases 𝓙            (SF b1 b2 b3) (2 * PF b1 b2 b3) with hna | hab
  · interval_cases b1
    · exact boxv1 hb2 hb3 hna hs
    · exact boxv2 hb2 hb3 hna hs
    · exact boxv3 hb2 hb3 hna hs
    · exact boxv4 hb2 hb3 hna hs
    · exact boxv5 hb2 hb3 hna hs
    · exact boxv6 hb2 hb3 hna hs
    · exact boxv7 hb2 hb3 hna hs
    · exact boxv8 hb2 hb3 hna hs
    · exact boxv9 hb2 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, 𝓗           , 𝔔           ]

private lemma qs_dec {b1 b2 b3 q e : ℕ} (h : qsOK b1 b2 b3 = true) (hq : q.Prime) (hlo : 33 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 15939 ≤ PF b1 b2 b3) : caseOK b1 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := 𝒰               he.ne' q
  have hqhi : q ≤ 625 := by
    by_contra hc
    have k1 : 626 * RQ 626 ≤ q * RQ q := 𝒞              (by omega) (RQ_mono (by omega))
    have k3 : 15939 * (q * RQ q) ≤ PF b1 b2 b3 * q ^ e * RQ q := by
      calc 15939 * (q * RQ q) = 15939 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 * q ^ e * RQ q := 𝒢                    _ (𝒞              hP k0)
    have k4 : 10 ^ 21 ≤ 15939 * (626 * RQ 626) := by norm_num [RQ]
    have k5 := 𝒥                   15939 k1
    omega
  have heq : e ≤ 5 := by
    by_contra hc
    have k1 : 33 ^ 6 ≤ q ^ e := (𝒽                   hlo _).trans (𝓂                    (by omega) (by omega))
    have k2 : 15939 * 33 ^ 6 * RQ 33 ≤ PF b1 b2 b3 * q ^ e * RQ q :=
      𝒞              (𝒞              hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 15939 * 33 ^ 6 * RQ 33 := by norm_num [RQ]
    omega
  have hmem : q ∈ 𝒬           33 297 2 := 𝔊.mpr               ⟨(q - 33) / 2, by omega, by omega⟩
  have h1 := 𝒻.mp                h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, 𝓔            ] at h1
  exact 𝒻.mp                h1 e (𝒦.mpr                 ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 q e : ℕ} (h : caseOK b1 b2 b3 q e = true) (hs : PF b1 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 q = false) :
    (14 ≤ Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 * sigmaPE q e) (2 * (PF b1 b2 b3 * q ^ e))) = true) ∨
    gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 * q ^ e)) (SF b1 b2 b3 * sigmaPE q e) (PF b1 b2 b3 * q ^ e) = true := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [𝓬            , 𝓔            , 𝒲              , 𝒩               , decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 : ℕ} (h : boxOK b1 b2 b3 = true) (hs : PF b1 b2 b3 * 2938330395 < 10 ^ 21) :
    2 * PF b1 b2 b3 ≤ SF b1 b2 b3 ∨ (baseOK (PF b1 b2 b3) (SF b1 b2 b3) [(3, 2), (7, b1), (11, b2), (23, b3)] = true ∧ qsOK b1 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [𝓬            , 𝓔            , 𝒲              , 𝒩               , decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 q1 q2 q3 q4 q5 q6 f1 f2 f3 f4 f5 f6 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime)
    (l1 : 33 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 q1 = false)
    (hlt : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 < 10 ^ 21) (hw : (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).properDivisors, d.Deficient) : False := by
  have k1 := 𝒰               hf1.ne' q1
  have z1 := hp1.pos
  have k2 := 𝒰               hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 35 ≤ q2 := by omega
  have k3 := 𝒰               hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 37 ≤ q3 := by omega
  have k4 := 𝒰               hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 39 ≤ q4 := by omega
  have k5 := 𝒰               hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 41 ≤ q5 := by omega
  have k6 := 𝒰               hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 43 ≤ q6 := by omega
  have hP := P0_le hb1 hb2 hb3
  have hPd := P0_dvd hb1 hb2 hb3
  have hPpos : 0 < PF b1 b2 b3 := by omega
  have s0 : PF b1 b2 b3 * 2938330395 < 10 ^ 21 := by
    calc PF b1 b2 b3 * 2938330395 = PF b1 b2 b3 * (33 * 35 * 37 * 39 * 41 * 43) := by norm_num
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒥                   _ (𝒞              (𝒞              (𝒞              (𝒞              (𝒞              ((show 33 ≤ q1 ^ f1 by omega)) (show 35 ≤ q2 ^ f2 by omega)) (show 37 ≤ q3 ^ f3 by omega)) (show 39 ≤ q4 ^ f4 by omega)) (show 41 ≤ q5 ^ f5 by omega)) (show 43 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) * (q1 + 10)) := by rfl
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒥                   _ (𝒞              (𝒞              (𝒞              (𝒞              ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega)) (show q1 + 10 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 * q1 ^ 6 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ 6 = PF b1 b2 b3 * (q1 * q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒥                   _ (𝒞              (𝒞              (𝒞              (𝒞              (𝒞              ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega)) (show q1 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ 5 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ 5 = PF b1 b2 b3 * q1 ^ f1 * (q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒥                   _ (𝒞              (𝒞              (𝒞              (𝒞              ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒥                   _ (𝒞              (𝒞              (𝒞              ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4 * q4) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒥                   _ (𝒞              (𝒞              ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz4 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 * q5) := by ring
      _ ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 ^ f5 * q6 ^ f6) := 𝒥                   _ (𝒞              ((show q5 ≤ q5 ^ f5 by omega)) (show q5 ≤ q6 ^ f6 by omega))
      _ = PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 15939 * 33 ≤ PF b1 b2 b3 * q1 ^ f1 := 𝒞              hP (show 33 ≤ q1 ^ f1 by omega)
  have M2 : 15939 * 33 * 35 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := 𝒞              M1 (show 35 ≤ q2 ^ f2 by omega)
  have M3 : 15939 * 33 * 35 * 37 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := 𝒞              M2 (show 37 ≤ q3 ^ f3 by omega)
  have M4 : 15939 * 33 * 35 * 37 * 39 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := 𝒞              M3 (show 39 ≤ q4 ^ f4 by omega)
  have M5 : 15939 * 33 * 35 * 37 * 39 * 41 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := 𝒞              M4 (show 41 ≤ q5 ^ f5 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have hApos : 0 < PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := 𝒳           (𝒳           (𝒳           (𝒳           (𝒳           (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)
  have hlt2 : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * 2 ≤ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := 𝒥                   _ (by omega)
  have hPA : PF b1 b2 b3 ∣ PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := 𝓅             hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b1 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d = SF b1 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact 𝓫                _ _
    have g2 : Nat.gcd (SF b1 b2 b3 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 * q1 ^ f1) := 𝓧                 _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 631) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1138) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2715) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 11366) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 194020) sz4 M4 (by norm_num) (by norm_num)) f5
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 631) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1138) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2715) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 11366) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 194020) sz4 M4 (by norm_num) (by norm_num)) f5
    rw [← hσ1] at hbb
    have ht : tailC 4 (q1 + 2) (PF b1 b2 b3 * q1 ^ f1) (PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    have hNle : PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 4 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (𝒸                       _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S199A202

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, -, prem4⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [𝓇              ] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S199A202.covB b1 b2 b3 q1 = true
  · simp only [Erdos470S199A202.covB, 𝒲              , 𝒩               , beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0 | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · subst hx0
      exact prem0 [(3, 2), (7, b1), (11, b2), (23, b3), (37, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem1 [(3, 2), (7, b1), (11, b2), (23, b3), (47, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem2 [(3, 2), (7, b1), (11, b2), (23, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [𝓇              ]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · exact prem4 [(3, 2), (7, b1), (11, b2), (23, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [𝓇              ]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S199A202.covB b1 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [𝓇              , 𝔐             ] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S199A202.PF b1 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S199A202.PF, 𝔑               , 𝔇              , 𝔏            , 𝔎           ,
        𝔄             , 𝔃            ]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S199A202.mainC hb1 hb2 hb3 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
