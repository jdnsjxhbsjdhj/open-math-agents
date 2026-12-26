import OMAReductions.R_oeis_a334353_R1_H3_R1

-- Step oeis-a334353.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a334353.R1.H3.R1
-- Credit: @seionwon
-- H1 := ∀ m : ℕ, 0 < m → m ≤ 300 → ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧
--   ∃ r : ℕ, ∑ a ∈ (m*b).divisors, a = r^12

namespace OMA_oeis_a334353_R1_H3_R1_H1

private def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d =>
    if d * d > n then true
    else if n % d = 0 then false
    else noDiv n k (d + 2)

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else if 64009 ≤ n then false
  else noDiv n 125 3

private lemma prime_of_no_small_dvd (n : ℕ) (h2 : 2 ≤ n)
    (h : ∀ d, 2 ≤ d → d * d ≤ n → ¬ d ∣ n) : Nat.Prime n := by
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hmin_le : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hmin_lt : n.minFac < n := lt_of_le_of_ne hmin_le hne
  have hmin_ge : 2 ≤ n.minFac := Nat.Prime.two_le (Nat.minFac_prime (by omega))
  have hsq : n.minFac * n.minFac ≤ n := by
    obtain ⟨q, hq⟩ := Nat.minFac_dvd n
    have hq_ge : n.minFac ≤ q := by
      have hq1 : q ≠ 1 := by intro h1; rw [h1, mul_one] at hq; omega
      have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
      have hqmin : q.minFac ∣ n := dvd_trans (Nat.minFac_dvd q) ⟨n.minFac, by linarith⟩
      have hle1 : n.minFac ≤ q.minFac :=
        Nat.minFac_le_of_dvd (Nat.Prime.two_le (Nat.minFac_prime hq1)) hqmin
      exact le_trans hle1 (Nat.minFac_le (by omega))
    nlinarith
  exact h n.minFac hmin_ge hsq (Nat.minFac_dvd n)

private lemma noDiv_sound (n k d : ℕ) (hd : Odd d) (h3 : 3 ≤ d)
    (hnd : noDiv n k d = true) (hcov : n < (d + 2 * k) * (d + 2 * k)) :
    ∀ q, d ≤ q → Odd q → q * q ≤ n → ¬ q ∣ n := by
  induction k generalizing d with
  | zero =>
    simp only [mul_zero, add_zero] at hcov
    intro q hq _ hqq
    have : d * d ≤ q * q := Nat.mul_le_mul hq hq
    omega
  | succ k ih =>
    unfold noDiv at hnd
    by_cases h1 : d * d > n
    · intro q hq _ hqq
      have : d * d ≤ q * q := Nat.mul_le_mul hq hq
      omega
    · simp only [h1, ↓reduceIte] at hnd
      by_cases h2 : n % d = 0
      · simp [h2] at hnd
      · simp only [h2, ↓reduceIte] at hnd
        intro q hq hodd hqq hdvd
        have hne : q ≠ d := by
          intro heq; subst heq
          exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        have hge : d + 2 ≤ q := by
          obtain ⟨a, ha⟩ := hd
          obtain ⟨b, hb⟩ := hodd
          omega
        exact ih (d + 2) (by obtain ⟨a, ha⟩ := hd; exact ⟨a + 1, by omega⟩) (by omega) hnd
          (by convert hcov using 2 <;> ring) q hge hodd hqq hdvd

private lemma isPrimeB_sound (n : ℕ) (h : isPrimeB n = true) : Nat.Prime n := by
  unfold isPrimeB at h
  by_cases h1 : n < 2
  · simp [h1] at h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : n = 2
  · subst h2; exact Nat.prime_two
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : n % 2 = 0
  · simp [h3] at h
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : 64009 ≤ n
  · simp [h4] at h
  simp only [h4, ↓reduceIte] at h
  refine prime_of_no_small_dvd n (by omega) ?_
  intro d hd2 hdd hdvd
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | hodd
  · have h2d : 2 ∣ d := ⟨k, by omega⟩
    exact h3 (Nat.mod_eq_zero_of_dvd (dvd_trans h2d hdvd))
  · have hd3 : 3 ≤ d := by obtain ⟨k, hk⟩ := hodd; omega
    exact noDiv_sound n 125 3 ⟨1, rfl⟩ (by omega) h (by omega) d hd3 hodd hdd hdvd

private inductive PTree
  | leaf (p : ℕ)
  | node (l r : PTree)

private def PTree.get : PTree → ℕ → ℕ
  | .leaf p, _ => p
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

private def PTree.allPrime : PTree → Bool
  | .leaf p => isPrimeB p
  | .node l r => l.allPrime && r.allPrime

private lemma PTree.get_prime (t : PTree) (ht : t.allPrime = true) (i : ℕ) :
    Nat.Prime (t.get i) := by
  induction t generalizing i with
  | leaf p => exact isPrimeB_sound p ht
  | node l r ihl ihr =>
    simp only [PTree.allPrime, Bool.and_eq_true] at ht
    simp only [PTree.get]
    split_ifs
    · exact ihl ht.1 _
    · exact ihr ht.2 _

private def poolTree : PTree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 15227)) (.node (.leaf 1879) (.leaf 56453))) (.node (.node (.leaf 443) (.leaf 31973)) (.node (.leaf 5281) (.leaf 2)))) (.node (.node (.node (.leaf 97) (.leaf 20807)) (.node (.leaf 3407) (.leaf 2))) (.node (.node (.leaf 947) (.leaf 44651)) (.node (.leaf 9343) (.leaf 2))))) (.node (.node (.node (.node (.leaf 31) (.leaf 17749)) (.node (.leaf 2591) (.leaf 2))) (.node (.node (.leaf 647) (.leaf 39761)) (.node (.leaf 7103) (.leaf 2)))) (.node (.node (.node (.leaf 233) (.leaf 25391)) (.node (.leaf 4297) (.leaf 2))) (.node (.node (.leaf 1163) (.leaf 51893)) (.node (.leaf 10667) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 11) (.leaf 16427)) (.node (.leaf 2129) (.leaf 59167))) (.node (.node (.leaf 563) (.leaf 34127)) (.node (.leaf 6389) (.leaf 2)))) (.node (.node (.node (.leaf 113) (.leaf 23003)) (.node (.leaf 3697) (.leaf 2))) (.node (.node (.leaf 1013) (.leaf 47303)) (.node (.leaf 10111) (.leaf 2))))) (.node (.node (.node (.node (.leaf 47) (.leaf 18749)) (.node (.leaf 2887) (.leaf 2))) (.node (.node (.leaf 773) (.leaf 41903)) (.node (.leaf 8663) (.leaf 2)))) (.node (.node (.node (.leaf 347) (.leaf 30671)) (.node (.leaf 4801) (.leaf 2))) (.node (.node (.leaf 1523) (.leaf 55259)) (.node (.leaf 12893) (.leaf 2))))))) (.node (.node (.node (.node (.node (.node (.leaf 5) (.leaf 15767)) (.node (.leaf 1951) (.leaf 58481))) (.node (.node (.leaf 491) (.leaf 33613)) (.node (.leaf 5333) (.leaf 2)))) (.node (.node (.node (.leaf 103) (.leaf 21683)) (.node (.leaf 3491) (.leaf 2))) (.node (.node (.leaf 971) (.leaf 45503)) (.node (.leaf 10007) (.leaf 2))))) (.node (.node (.node (.node (.leaf 41) (.leaf 18047)) (.node (.leaf 2843) (.leaf 2))) (.node (.node (.leaf 751) (.leaf 40343)) (.node (.leaf 7687) (.leaf 2)))) (.node (.node (.node (.leaf 317) (.leaf 27431)) (.node (.leaf 4391) (.leaf 2))) (.node (.node (.leaf 1277) (.leaf 52727)) (.node (.leaf 11447) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 17191)) (.node (.leaf 2311) (.leaf 2))) (.node (.node (.leaf 613) (.leaf 36979)) (.node (.leaf 6949) (.leaf 2)))) (.node (.node (.node (.leaf 137) (.leaf 23957)) (.node (.leaf 4231) (.leaf 2))) (.node (.node (.leaf 1097) (.leaf 49663)) (.node (.leaf 10223) (.leaf 2))))) (.node (.node (.node (.node (.leaf 67) (.leaf 19763)) (.node (.leaf 3361) (.leaf 2))) (.node (.node (.leaf 863) (.leaf 44179)) (.node (.leaf 9209) (.leaf 2)))) (.node (.node (.node (.leaf 383) (.leaf 31231)) (.node (.leaf 5087) (.leaf 2))) (.node (.node (.leaf 1733) (.leaf 55871)) (.node (.leaf 13967) (.leaf 2)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 15349)) (.node (.leaf 1907) (.leaf 57131))) (.node (.node (.leaf 487) (.leaf 32257)) (.node (.leaf 5323) (.leaf 2)))) (.node (.node (.node (.leaf 101) (.leaf 21023)) (.node (.leaf 3467) (.leaf 2))) (.node (.node (.leaf 953) (.leaf 45413)) (.node (.leaf 9521) (.leaf 2))))) (.node (.node (.node (.node (.leaf 37) (.leaf 17791)) (.node (.leaf 2663) (.leaf 2))) (.node (.node (.leaf 709) (.leaf 40031)) (.node (.leaf 7583) (.leaf 2)))) (.node (.node (.node (.leaf 241) (.leaf 26687)) (.node (.leaf 4373) (.leaf 2))) (.node (.node (.leaf 1249) (.leaf 52021)) (.node (.leaf 11093) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 13) (.leaf 16927)) (.node (.leaf 2213) (.leaf 59581))) (.node (.node (.leaf 577) (.leaf 35593)) (.node (.leaf 6857) (.leaf 2)))) (.node (.node (.node (.leaf 127) (.leaf 23063)) (.node (.leaf 3833) (.leaf 2))) (.node (.node (.leaf 1021) (.leaf 48767)) (.node (.leaf 10151) (.leaf 2))))) (.node (.node (.node (.node (.leaf 53) (.leaf 19219)) (.node (.leaf 2927) (.leaf 2))) (.node (.node (.leaf 853) (.leaf 42979)) (.node (.leaf 8783) (.leaf 2)))) (.node (.node (.node (.leaf 367) (.leaf 30757)) (.node (.leaf 5003) (.leaf 2))) (.node (.node (.leaf 1667) (.leaf 55469)) (.node (.leaf 13567) (.leaf 2))))))) (.node (.node (.node (.node (.node (.node (.leaf 7) (.leaf 15971)) (.node (.leaf 1997) (.leaf 58943))) (.node (.node (.leaf 499) (.leaf 33619)) (.node (.leaf 6173) (.leaf 2)))) (.node (.node (.node (.leaf 107) (.leaf 22751)) (.node (.leaf 3613) (.leaf 2))) (.node (.node (.leaf 983) (.leaf 46049)) (.node (.leaf 10091) (.leaf 2))))) (.node (.node (.node (.node (.leaf 43) (.leaf 18287)) (.node (.leaf 2861) (.leaf 2))) (.node (.node (.leaf 761) (.leaf 40361)) (.node (.leaf 7883) (.leaf 2)))) (.node (.node (.node (.leaf 337) (.leaf 28031)) (.node (.leaf 4447) (.leaf 2))) (.node (.node (.leaf 1409) (.leaf 53791)) (.node (.leaf 11551) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 23) (.leaf 17327)) (.node (.leaf 2543) (.leaf 2))) (.node (.node (.leaf 631) (.leaf 38393)) (.node (.leaf 6983) (.leaf 2)))) (.node (.node (.node (.leaf 191) (.leaf 25229)) (.node (.leaf 4259) (.leaf 2))) (.node (.node (.leaf 1151) (.leaf 49927)) (.node (.leaf 10657) (.leaf 2))))) (.node (.node (.node (.node (.leaf 71) (.leaf 20183)) (.node (.leaf 3391) (.leaf 2))) (.node (.node (.leaf 887) (.leaf 44207)) (.node (.leaf 9311) (.leaf 2)))) (.node (.node (.node (.leaf 431) (.leaf 31249)) (.node (.leaf 5237) (.leaf 2))) (.node (.node (.leaf 1777) (.leaf 56179)) (.node (.leaf 15137) (.leaf 2)))))))))

private lemma poolTree_allPrime : poolTree.allPrime = true := by rfl

private def sumDivRange (m : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if 0 < lo ∧ m % lo = 0 then lo else 0
  | d + 1, lo => sumDivRange m d lo + sumDivRange m d (lo + 2 ^ d)

private lemma sumDivRange_eq (m d lo : ℕ) :
    sumDivRange m d lo =
      ∑ x ∈ (Finset.Ico lo (lo + 2 ^ d)).filter (fun x => 0 < x ∧ x ∣ m), x := by
  induction d generalizing lo with
  | zero =>
    simp only [sumDivRange, pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    have hdiv : (m % lo = 0) ↔ lo ∣ m := ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩
    by_cases h : 0 < lo ∧ lo ∣ m
    · have h' : 0 < lo ∧ m % lo = 0 := ⟨h.1, hdiv.mpr h.2⟩
      simp [h, h']
    · have h' : ¬(0 < lo ∧ m % lo = 0) := fun x => h ⟨x.1, hdiv.mp x.2⟩
      simp [h, h']
  | succ d ih =>
    simp only [sumDivRange, ih]
    have hsplit : Finset.Ico lo (lo + 2 ^ (d + 1)) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union]
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d))
        (Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]

private lemma sumDivRange_nine (m : ℕ) (hm0 : 0 < m) (hm : m ≤ 300) :
    sumDivRange m 9 0 = ∑ a ∈ m.divisors, a := by
  rw [sumDivRange_eq]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨_, _, hxd⟩
    exact ⟨hxd, hm0.ne'⟩
  · rintro ⟨hxd, _⟩
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hxd hm0
    have hxle : x ≤ m := Nat.le_of_dvd hm0 hxd
    exact ⟨⟨Nat.zero_le _, by omega⟩, hx0, hxd⟩

private lemma coprime_prod_of_prime_not_mem (p : ℕ) (hp : Nat.Prime p) (L : List ℕ)
    (hnot : p ∉ L) (hL : ∀ q ∈ L, Nat.Prime q) : p.Coprime L.prod := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    have hq : Nat.Prime q := hL q (by simp)
    have hne : p ≠ q := fun h => hnot (by simp [h])
    exact ((Nat.coprime_primes hp hq).mpr hne).mul_right
      (ih (fun h => hnot (by simp [h])) (fun r hr => hL r (by simp [hr])))

private lemma sigma_mul_prime_prod (m : ℕ) (L : List ℕ) (_hm : 0 < m)
    (hnd : L.Nodup) (hp : ∀ p ∈ L, Nat.Prime p) (hcop : ∀ p ∈ L, ¬ p ∣ m) :
    0 < L.prod ∧ L.prod.Coprime m ∧
    ∑ a ∈ (m * L.prod).divisors, a = (∑ a ∈ m.divisors, a) * (L.map (· + 1)).prod := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    rw [List.nodup_cons] at hnd
    have hp_p : Nat.Prime p := hp p (by simp)
    have hcop_pm : p.Coprime m := hp_p.coprime_iff_not_dvd.mpr (hcop p (by simp))
    have htl := ih hnd.2 (fun q hq => hp q (by simp [hq])) (fun q hq => hcop q (by simp [hq]))
    have hcop_ptl : p.Coprime tl.prod :=
      coprime_prod_of_prime_not_mem p hp_p tl hnd.1 (fun q hq => hp q (by simp [hq]))
    refine ⟨Nat.mul_pos hp_p.pos htl.1, hcop_pm.mul_left htl.2.1, ?_⟩
    have hcop_all : (m * tl.prod).Coprime p :=
      hcop_pm.symm.mul_left hcop_ptl.symm
    rw [List.prod_cons, show m * (p * tl.prod) = (m * tl.prod) * p by ring,
        hcop_all.sum_divisors_mul, htl.2.2, hp_p.divisors,
        Finset.sum_pair hp_p.ne_one.symm, List.map_cons, List.prod_cons]
    ring

private def strictInc : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => decide (prev < x) && strictInc x xs

private lemma strictInc_gt {prev : ℕ} {xs : List ℕ} (h : strictInc prev xs = true) :
    ∀ y ∈ xs, prev < y := by
  induction xs generalizing prev with
  | nil => intro y hy; simp at hy
  | cons x xs ih =>
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact lt_trans h.1 (ih h.2 y hy)

private lemma strictInc_nodup {prev : ℕ} {xs : List ℕ} (h : strictInc prev xs = true) :
    xs.Nodup := by
  induction xs generalizing prev with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons]
    exact ⟨fun hx => lt_irrefl x (strictInc_gt h.2 x hx), ih h.2⟩

private def checkEntry (m : ℕ) (idxs : List ℕ) (r : ℕ) : Bool :=
  let ps := idxs.map (poolTree.get)
  strictInc 0 ps &&
  ps.all (fun p => decide (m % p ≠ 0)) &&
  decide (sumDivRange m 9 0 * (ps.map (· + 1)).prod = r ^ 12)

private lemma checkEntry_sound (m : ℕ) (hm0 : 0 < m) (hm : m ≤ 300)
    (idxs : List ℕ) (r : ℕ) (hc : checkEntry m idxs r = true) :
    ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧ ∃ r' : ℕ, ∑ a ∈ (m * b).divisors, a = r' ^ 12 := by
  unfold checkEntry at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  set ps := idxs.map poolTree.get
  have hnd : ps.Nodup := strictInc_nodup hc.1.1
  have hp : ∀ p ∈ ps, Nat.Prime p := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact PTree.get_prime poolTree poolTree_allPrime i
  have hcop : ∀ p ∈ ps, ¬ p ∣ m := by
    intro p hp hdvd
    exact hc.1.2 p hp (Nat.mod_eq_zero_of_dvd hdvd)
  obtain ⟨hpos, hcopm, hsig⟩ := sigma_mul_prime_prod m ps hm0 hnd hp hcop
  refine ⟨ps.prod, hpos, hcopm, r, ?_⟩
  rw [hsig, ← sumDivRange_nine m hm0 hm, hc.2]

private def checkBlock : ℕ → List (List ℕ × ℕ) → Bool
  | _, [] => true
  | m, (idxs, r) :: rest => checkEntry m idxs r && checkBlock (m + 1) rest

private lemma checkBlock_sound (start : ℕ) (L : List (List ℕ × ℕ))
    (hc : checkBlock start L = true) :
    ∀ m, start ≤ m → m < start + L.length → 0 < m → m ≤ 300 →
      ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧ ∃ r : ℕ, ∑ a ∈ (m * b).divisors, a = r ^ 12 := by
  induction L generalizing start with
  | nil => intro m h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨idxs, r⟩
    simp only [checkBlock, Bool.and_eq_true] at hc
    intro m h1 h2 hm0 hm
    by_cases heq : m = start
    · subst heq
      exact checkEntry_sound m hm0 hm idxs r hc.1
    · exact ih (start + 1) hc.2 m (by omega) (by simp at h2; omega) hm0 hm

private def blk1 : List (List ℕ × ℕ) := [
  ([], 1),
  ([40, 50, 55], 6),
  ([3, 21], 2),
  ([1, 16, 21, 92, 162], 14),
  ([31, 46, 50], 6),
  ([19, 40, 72], 6),
  ([1, 21], 2),
  ([19, 40, 46, 140, 159], 30),
  ([16, 18, 27, 31, 40, 46, 52, 92, 157, 162, 186], 1092),
  ([23, 40, 50], 6),
  ([19, 40, 72], 6),
  ([16, 21, 92, 162], 14),
  ([3, 8, 16, 92, 162], 14),
  ([19, 46, 50], 6),
  ([19, 46, 50], 6),
  ([19, 23, 31, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([23, 40, 50], 6),
  ([16, 18, 23, 27, 31, 50, 52, 92, 157, 162, 186], 1092),
  ([19, 31, 50, 140, 159], 30),
  ([16, 19, 31, 50, 92, 162], 42),
  ([21], 2),
  ([19, 40, 46], 6),
  ([19, 46, 50], 6),
  ([13, 31, 40, 140, 159], 30),
  ([19, 23, 31, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([16, 19, 31, 50, 92, 162], 42),
  ([13, 31, 50, 140, 159], 30),
  ([13, 16, 40, 50, 92, 162], 42),
  ([19, 31, 40, 140, 159], 30),
  ([19, 31, 40], 6),
  ([21], 2),
  ([16, 19, 31, 40, 92, 162], 42),
  ([19, 31, 50], 6),
  ([19, 31, 46], 6),
  ([19, 31, 50], 6),
  ([5, 18, 27, 31, 40, 46, 52, 92, 157, 162, 186], 1092),
  ([4, 7, 13, 20, 76, 108, 123, 135, 194], 228),
  ([13, 31, 40, 140, 159], 30),
  ([13, 16, 40, 50, 92, 162], 42),
  ([6, 40, 46, 140, 159], 30),
  ([16, 19, 31, 50, 92, 162], 42),
  ([13, 31, 50], 6),
  ([2, 13, 25, 50, 97, 131, 150], 66),
  ([13, 16, 31, 50, 92, 162], 42),
  ([16, 18, 19, 27, 31, 46, 52, 92, 157, 162, 186], 1092),
  ([19, 31, 40], 6),
  ([19, 31, 50], 6),
  ([13, 19, 30, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([6, 8, 9, 13, 76, 108, 123, 135, 194], 228),
  ([15, 19, 30, 106, 140, 141, 149, 159, 184, 197], 1860)
]

private def blk2 : List (List ℕ × ℕ) := [
  ([19, 31, 40], 6),
  ([10, 19, 31, 50, 92, 162], 42),
  ([19, 31, 46], 6),
  ([15, 19, 50, 140, 159], 30),
  ([19, 31, 40], 6),
  ([15, 19, 50, 140, 159], 30),
  ([6, 40, 50, 140, 159], 30),
  ([6, 40, 46, 140, 159], 30),
  ([13, 31, 40, 140, 159], 30),
  ([6, 16, 40, 50, 92, 162], 42),
  ([13, 23, 31, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([13, 31, 50], 6),
  ([16, 18, 19, 27, 31, 40, 52, 92, 157, 162, 186], 1092),
  ([31, 43, 46, 50, 60, 63, 92, 98, 101, 120, 139, 154, 161, 162, 181], 64008),
  ([13, 16, 31, 50, 92, 162], 42),
  ([13, 31, 40], 6),
  ([13, 17, 23, 31, 37, 62, 70, 81, 144], 204),
  ([13, 16, 31, 40, 92, 162], 42),
  ([13, 31, 50], 6),
  ([13, 31, 40], 6),
  ([19, 31, 40], 6),
  ([13, 16, 18, 23, 27, 40, 52, 92, 140, 157, 159, 162, 186], 5460),
  ([9, 13, 16, 18, 23, 27, 31, 32, 47, 52, 67, 73, 76, 92, 104, 108, 123, 132, 135, 157, 162, 165, 185, 186, 194], 18424224),
  ([4, 6, 7, 20, 76, 108, 123, 135, 194], 228),
  ([13, 19, 30, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([13, 16, 19, 50, 92, 140, 159, 162], 210),
  ([13, 31, 50], 6),
  ([6, 16, 40, 50, 92, 162], 42),
  ([6, 40, 50, 140, 159], 30),
  ([15, 19, 23, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([6, 11, 13, 40, 97, 131, 150], 66),
  ([13, 16, 31, 40, 92, 162], 42),
  ([13, 16, 31, 50, 92, 162], 42),
  ([6, 16, 19, 89, 92, 162], 42),
  ([15, 31, 40], 6),
  ([6, 13, 19, 25, 97, 131, 150], 66),
  ([15, 19, 50, 140, 159], 30),
  ([15, 19, 40, 140, 159], 30),
  ([6, 40, 46, 140, 159], 30),
  ([16, 18, 19, 23, 27, 40, 52, 92, 157, 162, 186], 1092),
  ([8, 16, 92, 162], 14),
  ([6, 16, 40, 50, 92, 162], 42),
  ([13, 15, 89], 6),
  ([13, 31, 40], 6),
  ([15, 19, 50, 140, 159], 30),
  ([15, 16, 19, 50, 92, 162], 42),
  ([3, 5, 8, 92, 162], 14),
  ([4, 6, 9, 12, 76, 108, 123, 135, 194], 228),
  ([15, 16, 18, 27, 31, 40, 52, 92, 157, 162, 186], 1092),
  ([5, 19, 23, 31, 92, 106, 149, 162, 171, 184, 197], 2604)
]

private def blk3 : List (List ℕ × ℕ) := [
  ([13, 14, 23, 31, 37, 62, 70, 81, 144], 204),
  ([13, 23, 50], 6),
  ([16, 19, 23, 24, 27, 40, 52, 92, 157, 162, 186], 1092),
  ([13, 16, 19, 40, 92, 140, 159, 162], 210),
  ([6, 40, 50], 6),
  ([19, 23, 40], 6),
  ([15, 31, 40], 6),
  ([16, 40, 89, 92, 140, 159, 162], 210),
  ([25, 30, 40, 46, 97, 131, 140, 150, 159], 660),
  ([6, 40, 46], 6),
  ([2, 4, 13, 20, 76, 108, 123, 135, 194], 228),
  ([13, 19, 23, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([4, 7, 9, 13, 76, 108, 123, 135, 194], 228),
  ([13, 19, 40, 140, 159], 30),
  ([13, 31, 40], 6),
  ([13, 16, 19, 40, 92, 140, 159, 162], 210),
  ([10, 18, 19, 27, 31, 46, 52, 92, 157, 162, 186], 1092),
  ([15, 19, 40, 140, 159], 30),
  ([13, 31, 40], 6),
  ([13, 19, 31, 140, 159], 30),
  ([0, 9, 13, 15, 16, 76, 92, 108, 123, 135, 162, 194], 1596),
  ([15, 19, 23, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([6, 16, 40, 50, 92, 162], 42),
  ([6, 16, 19, 89, 92, 162], 42),
  ([15, 16, 18, 27, 31, 40, 52, 92, 157, 162, 186], 1092),
  ([6, 16, 18, 27, 40, 46, 52, 92, 157, 162, 186], 1092),
  ([1, 3], 2),
  ([13, 14, 19, 21, 37, 62, 70, 81, 140, 144, 159], 1020),
  ([25, 30, 46, 50, 97, 131, 150], 132),
  ([15, 16, 19, 50, 92, 162], 42),
  ([6, 13, 19, 25, 97, 131, 150], 66),
  ([13, 16, 19, 50, 92, 162], 42),
  ([13, 19, 50, 140, 159], 30),
  ([15, 17, 19, 23, 37, 62, 70, 81, 144], 204),
  ([13, 19, 40, 140, 159], 30),
  ([15, 19, 31, 140, 159], 30),
  ([2, 4, 13, 29, 86, 113, 133, 152, 193], 276),
  ([15, 19, 50], 6),
  ([13, 16, 19, 50, 92, 140, 159, 162], 210),
  ([13, 16, 19, 50, 92, 162], 42),
  ([6, 40, 50], 6),
  ([6, 40, 46], 6),
  ([6, 16, 40, 50, 92, 162], 42),
  ([15, 16, 18, 19, 21, 27, 52, 92, 106, 140, 141, 149, 157, 159, 162, 184, 186, 197], 338520),
  ([15, 19, 40, 140, 159], 30),
  ([9, 15, 16, 18, 19, 23, 27, 32, 47, 52, 67, 73, 76, 92, 104, 108, 123, 132, 135, 157, 162, 165, 185, 186, 194], 18424224),
  ([2, 7, 9, 13, 76, 108, 123, 135, 194], 228),
  ([6, 16, 19, 20, 76, 92, 108, 123, 135, 162, 194], 1596),
  ([19, 46, 50, 57, 159], 30),
  ([13, 19, 21, 106, 140, 141, 149, 159, 184, 197], 1860)
]

private def blk4 : List (List ℕ × ℕ) := [
  ([4, 6, 9, 13, 76, 108, 123, 135, 194], 228),
  ([19, 31, 50, 57, 159], 30),
  ([16, 18, 19, 23, 27, 40, 52, 92, 157, 162, 186], 1092),
  ([15, 19, 50], 6),
  ([6, 40, 50], 6),
  ([6, 10, 40, 50, 92, 162], 42),
  ([15, 19, 31, 39, 48, 74, 105, 116, 147, 164, 167, 178, 183], 11376),
  ([13, 19, 40, 140, 159], 30),
  ([6, 40, 46], 6),
  ([15, 16, 19, 40, 92, 162], 42),
  ([6, 40, 50], 6),
  ([2, 11, 13, 40, 97, 131, 150], 66),
  ([0, 4, 13, 34, 51, 69, 78, 140, 159, 163, 170, 187], 2460),
  ([5, 19, 31, 50, 92, 162], 42),
  ([15, 19, 50], 6),
  ([15, 16, 19, 50, 92, 162], 42),
  ([6, 16, 40, 50, 92, 162], 42),
  ([6, 19, 50, 140, 159], 30),
  ([16, 31, 33, 45, 46, 50, 54, 66, 77, 90, 92, 109, 142, 158, 162, 176], 61488),
  ([13, 23, 40], 6),
  ([15, 16, 18, 19, 27, 40, 52, 92, 140, 157, 159, 162, 186], 5460),
  ([16, 25, 30, 31, 50, 92, 97, 131, 150, 162], 924),
  ([3, 7, 8, 28, 115, 127, 140, 143, 151, 159, 177], 1740),
  ([13, 19, 31, 140, 159], 30),
  ([13, 19, 23, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([13, 19, 21, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([13, 19, 40, 140, 159], 30),
  ([15, 19, 31, 140, 159], 30),
  ([15, 19, 40, 140, 159], 30),
  ([5, 18, 19, 27, 31, 46, 52, 92, 157, 162, 186], 1092),
  ([5, 18, 23, 27, 40, 50, 52, 92, 157, 162, 186], 1092),
  ([13, 16, 19, 50, 92, 162], 42),
  ([13, 19, 23, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([13, 19, 31, 140, 159], 30),
  ([0, 6, 12, 20, 76, 108, 123, 135, 194], 228),
  ([13, 19, 50], 6),
  ([13, 23, 50], 6),
  ([13, 16, 19, 50, 92, 162], 42),
  ([40, 89, 140, 159], 30),
  ([13, 19, 31, 140, 159], 30),
  ([6, 40, 50], 6),
  ([19, 43, 46, 50, 60, 63, 92, 98, 101, 120, 139, 154, 161, 162, 181], 64008),
  ([13, 19, 30, 56, 82, 95, 103, 111, 126, 172, 182, 190, 192], 13968),
  ([5, 19, 31, 50, 92, 162], 42),
  ([13, 16, 19, 50, 92, 162], 42),
  ([2, 4, 9, 13, 16, 76, 92, 108, 123, 135, 162, 194], 1596),
  ([6, 13, 15, 25, 97, 131, 150], 66),
  ([13, 16, 18, 23, 27, 40, 52, 92, 157, 162, 186], 1092),
  ([1, 8, 57, 159], 10),
  ([19, 23, 31, 57, 106, 141, 149, 159, 184, 197], 1860)
]

private def blk5 : List (List ℕ × ℕ) := [
  ([13, 17, 19, 23, 37, 62, 70, 81, 144], 204),
  ([14, 15, 19, 23, 37, 62, 70, 81, 144], 204),
  ([13, 19, 40, 140, 159], 30),
  ([13, 16, 19, 40, 92, 162], 42),
  ([15, 16, 19, 50, 92, 162], 42),
  ([13, 16, 23, 24, 27, 31, 52, 92, 157, 162, 186], 1092),
  ([6, 16, 18, 27, 40, 46, 52, 92, 157, 162, 186], 1092),
  ([10, 15, 19, 23, 92, 106, 149, 162, 171, 184, 197], 2604),
  ([13, 19, 40, 140, 159], 30),
  ([13, 19, 40], 6),
  ([23, 26, 40, 49, 50, 65, 71, 75, 79, 94, 122, 125, 140, 159, 191], 38160),
  ([15, 16, 19, 40, 92, 162], 42),
  ([6, 31, 50], 6),
  ([13, 23, 40], 6),
  ([25, 30, 40, 46, 97, 131, 150], 132),
  ([13, 31, 50, 57, 159], 30),
  ([6, 19, 89], 6),
  ([23, 25, 31, 46, 97, 131, 140, 150, 159], 660),
  ([9, 13, 16, 18, 19, 23, 27, 32, 47, 52, 67, 73, 76, 92, 104, 108, 123, 132, 135, 157, 162, 165, 185, 186, 194], 18424224),
  ([13, 16, 19, 40, 92, 162], 42),
  ([15, 16, 19, 50, 92, 162], 42),
  ([2, 4, 6, 20, 76, 108, 123, 135, 194], 228),
  ([6, 16, 19, 89, 92, 162], 42),
  ([13, 16, 19, 40, 92, 162], 42),
  ([15, 16, 18, 19, 21, 27, 52, 92, 106, 140, 141, 149, 157, 159, 162, 184, 186, 197], 338520),
  ([4, 6, 7, 9, 76, 108, 123, 135, 194], 228),
  ([3, 6, 9, 13, 76, 108, 123, 135, 194], 228),
  ([2, 13, 16, 89, 92, 140, 159, 162], 210),
  ([2, 6, 7, 22, 86, 113, 133, 140, 152, 159, 193], 1380),
  ([15, 19, 40], 6),
  ([13, 19, 50], 6),
  ([19, 31, 40, 57, 159], 30),
  ([16, 18, 19, 23, 27, 40, 52, 92, 157, 162, 186], 1092),
  ([10, 18, 19, 23, 27, 40, 52, 92, 157, 162, 186], 1092),
  ([15, 19, 50], 6),
  ([6, 16, 19, 50, 92, 140, 159, 162], 210),
  ([40, 89, 140, 159], 30),
  ([15, 19, 40], 6),
  ([13, 19, 40, 140, 159], 30),
  ([12, 15, 19, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([2, 11, 13, 50, 97, 131, 150], 66),
  ([1, 6, 9, 13, 16, 76, 92, 108, 123, 135, 162, 194], 1596),
  ([5, 18, 19, 27, 40, 46, 52, 92, 157, 162, 186], 1092),
  ([5, 13, 23, 31, 92, 106, 149, 162, 171, 184, 197], 2604),
  ([4, 6, 7, 9, 76, 108, 123, 135, 194], 228),
  ([13, 16, 19, 40, 92, 162], 42),
  ([16, 40, 89, 92, 140, 159, 162], 210),
  ([6, 19, 50, 140, 159], 30),
  ([13, 16, 19, 50, 92, 162], 42),
  ([13, 16, 18, 23, 27, 40, 52, 92, 157, 162, 186], 1092)
]

private def blk6 : List (List ℕ × ℕ) := [
  ([15, 16, 19, 50, 92, 162], 42),
  ([5, 18, 19, 27, 31, 40, 52, 92, 157, 162, 186], 1092),
  ([15, 19, 50], 6),
  ([13, 19, 50], 6),
  ([15, 19, 40], 6),
  ([5, 40, 53, 55, 72, 92, 107, 112, 119, 130, 145, 155, 160, 162, 180], 73584),
  ([13, 19, 30, 44, 57, 84, 121, 159, 166, 189, 196], 2580),
  ([25, 30, 31, 40, 97, 131, 150], 132),
  ([0, 4, 13, 20, 76, 108, 123, 135, 194], 228),
  ([10, 15, 19, 50, 92, 162], 42),
  ([15, 16, 18, 19, 27, 31, 52, 92, 140, 157, 159, 162, 186], 5460),
  ([2, 13, 19, 25, 97, 131, 150], 66),
  ([25, 30, 40, 46, 97, 131, 150], 132),
  ([6, 19, 40, 140, 159], 30),
  ([7, 31, 40], 6),
  ([6, 19, 50, 140, 159], 30),
  ([13, 19, 31, 140, 159], 30),
  ([7, 13, 16, 17, 31, 37, 62, 70, 81, 92, 144, 162], 1428),
  ([15, 19, 31, 140, 159], 30),
  ([6, 19, 40, 140, 159], 30),
  ([13, 14, 15, 31, 37, 62, 70, 81, 144], 204),
  ([13, 15, 21, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([16, 50, 89, 92, 162], 42),
  ([2, 4, 6, 29, 86, 113, 133, 152, 193], 276),
  ([13, 19, 21, 106, 140, 141, 149, 159, 184, 197], 1860),
  ([16, 40, 89, 92, 162], 42),
  ([7, 9, 13, 16, 27, 31, 52, 57, 61, 76, 83, 91, 92, 93, 96, 102, 108, 114, 123, 135, 137, 146, 153, 157, 159, 162, 169, 186, 194], 692153280),
  ([6, 16, 19, 50, 92, 140, 159, 162], 210),
  ([15, 16, 18, 19, 27, 50, 52, 92, 157, 162, 186], 1092),
  ([6, 19, 40, 140, 159], 30),
  ([13, 31, 35, 36, 42, 50, 59, 64, 117, 128, 138, 159, 168, 174], 16920),
  ([13, 19, 40], 6),
  ([8, 12, 19, 41, 58, 68, 80, 85, 87, 100, 118, 136, 140, 148, 156], 25560),
  ([13, 16, 19, 40, 92, 162], 42),
  ([6, 19, 50, 140, 159], 30),
  ([13, 16, 19, 40, 92, 162], 42),
  ([13, 16, 19, 50, 92, 162], 42),
  ([5, 18, 19, 27, 30, 40, 52, 92, 157, 162, 186], 1092),
  ([3, 4, 8, 38, 88, 99, 110, 124, 129, 134, 140, 162, 173, 175, 179, 188, 195], 257880),
  ([13, 15, 31, 140, 159], 30),
  ([5, 13, 40, 50, 92, 162], 42),
  ([5, 9, 13, 18, 23, 27, 31, 32, 47, 52, 67, 73, 76, 92, 104, 108, 123, 132, 135, 157, 162, 165, 185, 186, 194], 18424224),
  ([5, 19, 31, 50, 92, 162], 42),
  ([2, 6, 7, 9, 76, 108, 123, 135, 194], 228),
  ([13, 19, 31, 140, 159], 30),
  ([1, 2, 6, 20, 76, 108, 123, 135, 140, 159, 194], 1140),
  ([6, 19, 50, 140, 159], 30),
  ([19, 31, 40, 57, 159], 30),
  ([13, 16, 19, 50, 92, 162], 42),
  ([5, 13, 19, 30, 92, 106, 149, 162, 171, 184, 197], 2604)
]

private lemma blk1_ok : checkBlock 1 blk1 = true := by rfl
private lemma blk2_ok : checkBlock 51 blk2 = true := by rfl
private lemma blk3_ok : checkBlock 101 blk3 = true := by rfl
private lemma blk4_ok : checkBlock 151 blk4 = true := by rfl
private lemma blk5_ok : checkBlock 201 blk5 = true := by rfl
private lemma blk6_ok : checkBlock 251 blk6 = true := by rfl

private lemma blk1_len : blk1.length = 50 := rfl
private lemma blk2_len : blk2.length = 50 := rfl
private lemma blk3_len : blk3.length = 50 := rfl
private lemma blk4_len : blk4.length = 50 := rfl
private lemma blk5_len : blk5.length = 50 := rfl
private lemma blk6_len : blk6.length = 50 := rfl

end OMA_oeis_a334353_R1_H3_R1_H1

open OMA_oeis_a334353_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a334353_R1_H3_R1.H1 := by
  intro m hm0 hm
  by_cases h1 : m ≤ 50
  · exact checkBlock_sound 1 blk1 blk1_ok m (by omega) (by rw [blk1_len]; omega) hm0 hm
  · by_cases h2 : m ≤ 100
    · exact checkBlock_sound 51 blk2 blk2_ok m (by omega) (by rw [blk2_len]; omega) hm0 hm
    · by_cases h3 : m ≤ 150
      · exact checkBlock_sound 101 blk3 blk3_ok m (by omega) (by rw [blk3_len]; omega) hm0 hm
      · by_cases h4 : m ≤ 200
        · exact checkBlock_sound 151 blk4 blk4_ok m (by omega) (by rw [blk4_len]; omega) hm0 hm
        · by_cases h5 : m ≤ 250
          · exact checkBlock_sound 201 blk5 blk5_ok m (by omega) (by rw [blk5_len]; omega) hm0 hm
          · exact checkBlock_sound 251 blk6 blk6_ok m (by omega) (by rw [blk6_len]; omega) hm0 hm
