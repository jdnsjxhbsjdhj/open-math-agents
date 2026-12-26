import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel
/-
# Four further primes after 3·5ᵃ·11ᵇ·23ⁱ

Lift the subset-sum interval [26,3091] of the proper divisors of 3795. For
each new prime q first adjoin q, 3q, 5q, 11q and 15q, then use residues
modulo q. If an intermediate interval is too short, the small deficient
prefix has deficit at least 30, contradicting abundance via geometric bounds.
If the last prime p is too large, at least one of 5, 11 or 23 has exponent
one. The deficit of n/p is then divisible by 6, so the excess lies in the
preceding interval.

Represent 6, 14 and 18 by pairs. To exclude 2, 10 and 22, project the
excess equation modulo successive prefix divisor sums. Geometric bounds
restrict the first three fresh primes and handle the final prime.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddTwentyThreeFourMore
open Finset ArithmeticFunction

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertSorted x as

private def sortDivisors : List ℕ → List ℕ
  | [] => []
  | a :: as => insertSorted a (sortDivisors as)

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => powList p e ++ [p ^ (e + 1)]

private def properDivsFromSpecs (specs : List (ℕ × ℕ)) (m : ℕ) : List ℕ :=
  let ds := specs.foldl (fun ds pe => ds.flatMap fun d => (powList pe.1 pe.2).map (d * ·)) [1]
  sortDivisors (ds.filter (· < m))

private def checkDivSet (specs : List (ℕ × ℕ)) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromSpecs specs m
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == targetSum) &&
  decide (2 * C ≤ Spref) &&
  checkBitsRange bits C (Spref - C) &&
  checkGreedy C Spref rest

private lemma checkDivSet_sound {specs : List (ℕ × ℕ)} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet specs m prefLen C targetSum = true) :
    Covered m.properDivisors C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromSpecs specs m
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) C (pref.sum + rest.sum - C) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add, hsum_eq] at hcov_all
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hcov_all x hlo hhi
  refine ⟨t, fun d hd => ?_, hs⟩
  have h1 := hdvd d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private def Residues (m p A : ℕ) : Prop :=
  ∀ r < p, ∃ d ≤ A, d % p = r ∧
    ∃ t ⊆ m.properDivisors, (∀ a ∈ t, ¬p ∣ a) ∧ ∑ a ∈ t, a = d

private lemma residues_mono {m n p A : ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : Residues m p A) : Residues n p A := by
  intro r hr
  obtain ⟨d, hd, he, t, ht, hp, hsum⟩ := h r hr
  exact ⟨d, hd, he, t, ht.trans (properDivisors_mono hmn hn), hp, hsum⟩

private def checkResidues (m p A : ℕ) (ds : List ℕ) : Bool :=
  let mask := subsetMask ds
  strictlyInc ds &&
    ds.all (fun d => m % d == 0 && decide (d < m) && decide (¬ p ∣ d)) &&
    (List.range p).all fun r => (List.range (A + 1)).any fun v => v % p == r && mask.testBit v

private lemma checkResidues_sound {m p A : ℕ} {ds : List ℕ}
    (h : checkResidues m p A ds = true) : Residues m p A := by
  simp only [checkResidues, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hinc, hds⟩, hres⟩ := h
  intro r hr
  obtain ⟨v, hv, hvr⟩ := List.any_eq_true.mp (hres r (List.mem_range.mpr hr))
  simp only [Bool.and_eq_true] at hvr
  obtain ⟨hvr, hbit⟩ := hvr
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hinc) hbit
  refine ⟨v, by have := List.mem_range.mp hv; omega, beq_iff_eq.mp hvr, t, ?_, ?_, hsum⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact h.2

private lemma residues_of_cover {m p C T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
    (hT : C + p - 1 ≤ T) (hcov : Covered m.properDivisors C T) :
    Residues m p (C + p - 1) := by
  intro r hr
  let d := C + (r + p - C % p) % p
  have hmod := Nat.mod_lt (r + p - C % p) hp
  have hCmod := Nat.mod_lt C hp
  have hl : C ≤ d := Nat.le_add_right _ _
  have hd : d ≤ C + p - 1 := by dsimp [d]; omega
  have hrem : d % p = r := by
    change (C + (r + p - C % p) % p) % p = r
    calc
      _ = (C % p + ((r + p - C % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = (C % p + (r + p - C % p)) % p := by
        have h := Nat.add_mod (C % p) (r + p - C % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by rw [show C % p + (r + p - C % p) = r + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨t, ht, hsum⟩ := hcov d hl (hd.trans hT)
  exact ⟨d, hd, hrem, t, ht, fun x hx hx' => hnd (hx'.trans (Nat.mem_properDivisors.mp (ht hx)).1), hsum⟩

private lemma cover_mul {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (gap : ∀ x : ℕ, T < x → x < p*C + A → ∃ u ⊆ (m*p).properDivisors, ∑ d ∈ u, d = x) : Covered (m * p).properDivisors C (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
  by_cases hstep : x < p*C+A
  · exact gap x (by omega) hstep
  obtain ⟨a, ha, hamod, u, hu, hfree, hsum⟩ := hres (x % p) (Nat.mod_lt x hp)
  have hax : a ≤ x := by omega
  have hpa : p ∣ x - a := Nat.ModEq.dvd' hamod
  obtain ⟨y, hy⟩ := hpa
  have hxy : x = a + p * y := by omega
  have hyl : C ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  have hyh : y ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p T]
    omega
  obtain ⟨t, ht, hts⟩ := hcov y hyl hyh
  have hdis : Disjoint u (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz hzi
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hzi
    exact hfree _ hz (dvd_mul_right p d)
  refine ⟨u ∪ t.image (p * ·), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hsub (hu hz)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (ht hd)
      rw [mul_comm p d]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdiv p, Nat.mul_lt_mul_of_pos_right hlt hp⟩
  · rw [Finset.sum_union hdis, hsum,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
      ← Finset.mul_sum, hts, hxy]

private lemma cover_mul_pow {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    have hpow : 0 < p ^ e := pow_pos hp _
    have hm' := Nat.mul_pos hm hpow
    have hstep' := hstep.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T hpow) 1)
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih (by intros;omega)


private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private lemma sigma_bound (p e a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) ≤ p ^ e * a := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hg := geom_sum_mul_of_one_le hp1 (e + 1)
  rw [← sigma_one_apply_prime_pow hp] at hg
  have hx : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    have hpos : 0 < p ^ (e + 1) := Nat.pow_pos hp.pos
    omega
  have hh : p ^ e ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun k : ℕ => p ^ k) (fun _ _ => Nat.zero_le _) (by simp)
  have hmul := Nat.mul_le_mul_right (p - a) hh
  have hp' : p - 1 = (a - 1) + (p - a) := by omega
  have hpa : p = a + (p - a) := by omega
  rw [hp', Nat.mul_add, pow_succ] at hx
  have hsplit : p ^ e * p = p ^ e * a + p ^ e * (p - a) := by
    calc p ^ e * p = p ^ e * (a + (p - a)) := congrArg (p ^ e * ·) hpa
      _ = _ := Nat.mul_add ..
  omega

private lemma bound_mul {s t a b c d n m : ℕ}
    (h₁ : s * a ≤ n * b) (h₂ : t * c ≤ m * d) :
    (s * t) * (a * c) ≤ (n * m) * (b * d) := by
  calc (s * t) * (a * c) = (s * a) * (t * c) := by ac_rfl
    _ ≤ (n * b) * (m * d) := Nat.mul_le_mul h₁ h₂
    _ = (n * m) * (b * d) := by ac_rfl

private lemma sigma_list (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 ((l.map fun x => x.1 ^ x.2).prod) = (l.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcop : (a.1 ^ a.2).Coprime (l.map fun x => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hab := (List.pairwise_cons.mp hs).1 b hb
      have hcop' : a.1.Coprime b.1 :=
        (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr hab.ne
      exact (hcop'.pow_left _).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun x hx => hp x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hs).2]

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.sum_mul, Finset.sum_range_succ' (fun i => p ^ i) (e + 1)]
    simp only [pow_zero, pow_succ]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]
private abbrev J (a b : ℕ) := 165*(5^a*11^b)
private abbrev S (a b : ℕ) := 4*powerSum 5 (a+1)*powerSum 11 (b+1)
private lemma jb (a b : ℕ) : 165 ≤ J a b := Nat.le_mul_of_pos_right _ (by positivity)

private lemma pb (a b : ℕ) : 0 < J a b := lt_of_lt_of_le (by decide) (jb a b)

private lemma fbase (a b : ℕ) : J a b = 3^1*5^(a+1)*11^(b+1) := by unfold J;rw [pow_add,pow_add];ring

private lemma cover_last {m p T : ℕ} (hm : 15 < m) (h15 : 15 ∣ m) (h3 : 3 ∣ m) (h5 : 5 ∣ m)
    (h11 : 11 ∣ m) (hp : 23 ≤ p) (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 26 T)
    (step : 2*p + 26 ≤ T) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 26 (T * p ^ e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 26+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 26 (T*p) := by
    apply cover_mul mp pp hres hcov
    intro x hx high
    have fresh (v : ℕ) : v*p ∉ m.properDivisors := fun h =>
      hnd (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
    have f1 := fresh 1
    have f3 := fresh 3
    have f5 := fresh 5
    have f11 := fresh 11
    have f15 := fresh 15
    have c1 := subsetSumIntervalInsert f1 hcov (by omega)
    have c3 := subsetSumIntervalInsert (v:=3*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c1 (by omega)
    have c5 := subsetSumIntervalInsert (v:=5*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c3 (by omega)
    have c11 := subsetSumIntervalInsert (v:=11*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c5 (by omega)
    have c15 := subsetSumIntervalInsert (v:=15*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c11 (by omega)
    have ins (v : ℕ) (dv : v ∣ m) (lt : v < m) : v*p ∈ (m*p).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp⟩
    obtain ⟨u,hu,hs⟩ := c15 x (by omega) (by omega)
    exact ⟨u, hu.trans (Finset.insert_subset (ins 15 h15 hm) (Finset.insert_subset (ins 11 h11 (by omega)) (Finset.insert_subset (ins 5 h5 (by omega))
      (Finset.insert_subset (ins 3 h3 (by omega)) (Finset.insert_subset (ins 1 (one_dvd _) (by omega))
        (properDivisors_mono (dvd_mul_right m p) (Nat.mul_pos mp pp))))))), hs⟩
  cases e with
  | zero => simpa using hcov
  | succ e =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow (Nat.mul_pos mp pp) pp
      (residues_mono (dvd_mul_right m p) (Nat.mul_pos mp pp) hres) first
    have := Nat.mul_le_mul_right p (show 64 ≤ T by omega)
    omega

private abbrev R (a b z : ℕ) := 5^a*11^b*23^z

private lemma base_cov (a b z : ℕ) : Covered (3795 * R a b z).properDivisors 26 (3091 * R a b z) := by
  have base : Covered (3795:ℕ).properDivisors 26 3091 :=
    checkDivSet_sound (specs := [(3,1),(5,1),(11,1),(23,1)]) (prefLen := 10) (targetSum := 3117) (by decide +kernel)
  have r5 : Residues 3795 5 48 := checkResidues_sound (ds:=[1,3,11,33]) (by decide +kernel)
  have r11 : Residues 3795 11 90 := checkResidues_sound (ds:=[1,3,5,15]) (by decide +kernel)
  have r13 : Residues 3795 23 90 := checkResidues_sound (ds:=[1,3,5,11,15,33]) (by decide +kernel)
  have c1 := cover_mul_pow (by decide) (by decide) r5 base (by decide) a
  have h : 0 < 5^a := by positivity
  have pos : 0 < 3795*5^a := by positivity
  have c2 := cover_mul_pow pos (by decide) (residues_mono (dvd_mul_right _ _) pos r11) c1 (by omega) b
  have v := Nat.mul_pos h (show 0 < 11^b by positivity)
  have pos2 := Nat.mul_pos pos (show 0 < 11^b by positivity)
  have step : 23*26+90 ≤ 3091*5^a*11^b+1 := by rw [mul_assoc];omega
  have c3 := cover_mul_pow pos2 (by decide) (residues_mono
    (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) pos2 r13) c2 step z
  simpa only [R,mul_assoc] using c3

private lemma prefix_eq (a b z : ℕ) : J a b * 23^(z+1) = 3795 * R a b z := by
  unfold J R; rw [pow_succ]; ring

private def multiplier (J S E : ℕ) : ℕ :=
  let g := Nat.gcd (2*J) S
  let modulus := S/g
  if E % g != 0 then modulus else
    (Nat.gcdA (2*J/g) modulus % (modulus : ℤ)).toNat

private def quick (J S E : ℕ) : Bool :=
  let w := multiplier J S E
  let a := w*(2*J)%S
  let b := w*E%S
  decide (0 < b ∧ a*(10^21/J)+b < S)

private lemma quick_ok {J S E s z : ℕ} (ok : quick J S E = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) : False := by
  let w := multiplier J S E
  unfold quick at ok
  dsimp only at ok
  obtain ⟨lo, hi⟩ := of_decide_eq_true ok
  have hz : z ≤ 10^21 / J := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact bound.le)
  have reduced : (w*(2*J) % S * z + w*E % S) % S = 0 := by
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [mul_assoc, ← Nat.mul_add, ← eq, mul_left_comm, Nat.mul_mod_right]
  have hs := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left (w*(2*J)%S) hz) (w*E%S)) hi
  rw [Nat.mod_eq_of_lt hs] at reduced
  exact Nat.ne_of_gt (Nat.add_pos_right _ lo) reduced


private def candidates (limit : ℕ) : List ℕ :=
  (List.range' 25 (limit-25)).filter fun x => Nat.gcd x (Nat.factorial 24) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^13*p^d) && (List.range' 1 12).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def excludes (J S E : ℕ) : Bool := decide (2*J+E < S) || quick J S E

private lemma sigma_ge (p e : ℕ) (hp : p.Prime) : p^e ≤ sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _) (by simp)

private lemma excludes_ok {J S E s z : ℕ} (test : excludes J S E = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) (zp : 0 < z) (ge : z ≤ s) : False := by
  rw [excludes, Bool.or_eq_true, decide_eq_true_eq] at test
  rcases test with large|q
  · have h := (Nat.mul_lt_mul_of_pos_right large zp).trans_le (Nat.mul_le_mul_left S ge)
    rw [add_mul,eq] at h
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right E zp)) (Nat.lt_of_add_lt_add_left h)
  exact quick_ok q pos bound eq

private def limit (r J S : ℕ) := r+1+r*S/(2*J-S)

private lemma limit_gt {r : ℕ} (hr : 1 ≤ r) (J S : ℕ) : 1 < limit r J S := by
  exact (show 1 < r+1 by omega).trans_le (Nat.le_add_right _ _)

private def branchTest (a b i E : ℕ) : Bool :=
  let n := J a b * 23^i
  let s := S a b * powerSum 23 i
  decide (10^21 ≤ n*25^4) || quick n s E ||
    (scan n s 25 3 170 fun z u l => excludes z u E ||
        (let c := limit 3 z u
         decide (u*c^3 ≤ 2*z*(c-1)^3) &&
          scan z u l 2 c fun w v l' => excludes w v E ||
            (let d := limit 2 w v
             decide (v*d^2 ≤ 2*w*(d-1)^2) &&
              scan w v l' 1 d fun h k lo => excludes h k E || decide (k*lo ≤ 2*h*(lo-1)))))

private abbrev Verified : Prop := ∀ a ∈ List.range 18, ∀ b ∈ List.range 12,
  ∀ i ∈ List.range' 1 11, ∀ E ∈ [2,10,22], branchTest a b i E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 25 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 24) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-25, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 13 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 12 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)


private lemma too_small3 {J S E v k m p f e t : ℕ} (vl : 1 < v)
    (kp : k.Prime) (kl : v ≤ k) (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^3 ≤ 2 * J * (v - 1)^3) (ep : 0 < E)
    (eq : S * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*J * (k^f*(m^e*p^t)) + E) : False := by
  have hb := (bound_mul (sigma_bound k f v kp vl.le kl)
      (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl)))
  have hb' : (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) * (v-1)^3 ≤ (k^f*(m^e*p^t)) * v^3 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^3)] at hh
  have pos : 0 < v^3 * (v-1)^3 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh

private lemma too_small2 {J S E v m p e t : ℕ} (vl : 1 < v)
    (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^2 ≤ 2 * J * (v - 1)^2) (ep : 0 < E)
    (eq : S * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*J * (m^e*p^t) + E) : False := by
  have hb := (bound_mul (sigma_bound m e v mp vl.le ml) (sigma_bound p t v pp vl.le pl))
  have hb' : (sigma 1 (m^e)*sigma 1 (p^t)) * (v-1)^2 ≤ (m^e*p^t) * v^2 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^2)] at hh
  have pos : 0 < v^2 * (v-1)^2 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh

set_option maxHeartbeats 2000000 in
private lemma scan_excludes {a b x g k m p i c f e t E : ℕ}
    (xp : x.Prime) (hi : 0 < i)
    (gp : g.Prime) (gl : 25 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (sz0 : J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21) (hx : x = 23) (gu : g < 170) (ok : Verified) (em : E ∈ [2,10,22])
    (eq0 : S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) = 2 * J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) + E) : False := by
  subst x
  have ep : 0 < E := by simp at em; omega
  have jp0 := pb a b
  have L0 : 23 ≤ (23:ℕ)^i := (show 23 ≤ (23:ℕ) by omega).trans (Nat.le_self_pow hi.ne' 23)
  have L1 : 25 ≤ g^c := (show 25 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 25 ≤ k^f := (show 25 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 25 ≤ m^e := (show 25 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 25 ≤ p^t := (show 25 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have small := (Nat.mul_le_mul_left _ (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
  have va : a < 18 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 11^b by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have vb : b < 12 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 11) h).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 5^a by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have il : i ∈ List.range' 1 11 := by
    have vs : i < 12 := by
      by_contra! h
      have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0<23) h) (Nat.mul_le_mul L1
          (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
      exact absurd no (by decide)
    rw [List.mem_range']; exact ⟨i-1,by omega,by omega⟩
  have sz1 : J a b*23^i * (g^c*(k^f*(m^e*p^t))) < 10^21 := by simpa only [mul_assoc] using sz0
  have n1 : J a b*23^i * 25^4 < 10^21 := by
    have low := (Nat.mul_le_mul ((show 25 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 25 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 25 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 25 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))
    have h : 25^4 ≤ (g^c*(k^f*(m^e*p^t))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz1
  have eq1 : S a b*sigma 1 (23^i) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2*(J a b*23^i) * (g^c*(k^f*(m^e*p^t))) + E := by
    simpa only [mul_assoc] using eq0
  have jp1 := Nat.mul_pos jp0 (pow_pos xp.pos i)
  have test1 := ok a (List.mem_range.mpr va) b (List.mem_range.mpr vb) i il E em
  simp only [branchTest, ← powerSum_eq_sigma xp,Bool.or_eq_true,decide_eq_true_eq] at test1
  rcases test1 with (no|q)|test1
  · exact (not_le_of_gt n1) no
  · exact quick_ok q jp1 sz1 eq1
  have sz2 : J a b*23^i*g^c * (k^f*(m^e*p^t)) < 10^21 := by simpa only [mul_assoc] using sz0
  have n2 : J a b*23^i*g^c * g^3 < 10^21 := by
    have low := (Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))
    have h : g^3 ≤ (k^f*(m^e*p^t)) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz2
  have eq2 : S a b*sigma 1 (23^i)*sigma 1 (g^c) * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*(J a b*23^i*g^c) * (k^f*(m^e*p^t)) + E := by
    simpa only [mul_assoc] using eq0
  have jp2 := Nat.mul_pos jp1 (pow_pos gp.pos c)
  have test2 := scan_ok test1 gp (by omega) gl gu hc n2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test2
  rcases test2 with q|⟨geo2,test2⟩
  · have := kp.pos; have := mp.pos; have := pp.pos
    exact excludes_ok q jp2 sz2 eq2 (by positivity)
      (Nat.mul_le_mul (sigma_ge k f kp) (Nat.mul_le_mul (sigma_ge m e mp) (sigma_ge p t pp)))
  have ku : k < limit 3 (J a b*23^i*g^c) (S a b*sigma 1 (23^i)*sigma 1 (g^c)) := by
    by_contra! h
    exact too_small3 (limit_gt (by decide : 1 ≤ 3) _ _) kp h mp (by omega) pp (by omega) geo2 ep eq2
  have sz3 : J a b*23^i*g^c*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using sz0
  have n3 : J a b*23^i*g^c*k^f * k^2 < 10^21 := by
    have low := (Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h : k^2 ≤ (m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz3
  have eq3 : S a b*sigma 1 (23^i)*sigma 1 (g^c)*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*(J a b*23^i*g^c*k^f) * (m^e*p^t) + E := by
    simpa only [mul_assoc] using eq0
  have jp3 := Nat.mul_pos jp2 (pow_pos kp.pos f)
  have test3 := scan_ok test2 kp (by omega) kl ku hf n3
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test3
  rcases test3 with q|⟨geo3,test3⟩
  · have := mp.pos; have := pp.pos
    exact excludes_ok q jp3 sz3 eq3 (by positivity) (Nat.mul_le_mul (sigma_ge m e mp) (sigma_ge p t pp))
  have mu : m < limit 2 (J a b*23^i*g^c*k^f) (S a b*sigma 1 (23^i)*sigma 1 (g^c)*sigma 1 (k^f)) := by
    by_contra! h
    exact too_small2 (limit_gt (by decide : 1 ≤ 2) _ _) mp h pp (by omega) geo3 ep eq3
  have sz4 : J a b*23^i*g^c*k^f*m^e * p^t < 10^21 := by simpa only [mul_assoc] using sz0
  have n4 : J a b*23^i*g^c*k^f*m^e * m^1 < 10^21 := by
    have low := ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    have h : m^1 ≤ p^t := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz4
  have eq4 : S a b*sigma 1 (23^i)*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e) * sigma 1 (p^t) = 2*(J a b*23^i*g^c*k^f*m^e) * p^t + E := by
    simpa only [mul_assoc] using eq0
  have jp4 := Nat.mul_pos jp3 (pow_pos mp.pos e)
  have test4 := scan_ok test3 mp (by omega) ml mu he n4
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test4
  rcases test4 with q | bound
  · exact excludes_ok q jp4 sz4 eq4 (pow_pos pp.pos t) (sigma_ge p t pp)
  have hb := bound_mul bound (sigma_bound p t (m+2) pp (by omega) pl)
  rw [eq4, mul_comm (m+2-1)] at hb
  have pos : 0 < (m+2)*(m+2-1) := Nat.mul_pos (by omega) (by omega)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hb

private lemma last_interval {Y p t E : ℕ} (yl : 25*25*23 ≤ Y)
    (pp : p.Prime) (ht : 0 < t) (large : 3091*Y < 2*p+26)
    (sz : 3795*Y*p^t < 10^21)
    (df : ∀ d ∈ (3795*Y*p^t).properDivisors, d.Deficient)
    (balance : sigma 1 (3795*Y*p^t) = 2*(3795*Y*p^t)+E)
    (cp : p.Coprime (3795*Y)) (d6 : 6 ∣ sigma 1 (3795*Y))
    (cov : Covered (3795*Y).properDivisors 26 (3091*Y)) (el : 26 ≤ E) :
    ∃ u ⊆ (3795*Y*p^t).properDivisors, ∑ d ∈ u, d = E := by
  have one : t = 1 := by
    by_contra! h
    have bound := (Nat.pow_le_pow_left (by omega : 7000000 ≤ p) 2).trans
      (Nat.pow_le_pow_right pp.pos (by omega : 2 ≤ t))
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 3795 yl) bound).trans_lt sz
    exact absurd this (by decide)
  have da := df (3795*Y) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
    lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ pp.one_lt ht.ne')⟩)
  have ds : sigma 1 (3795*Y) < 2*(3795*Y) := by
    rw [sigma_one_apply]
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=3795*Y)
    unfold Nat.Deficient at da
    omega
  have gap := Nat.mul_le_mul_right p (show sigma 1 (3795*Y)+6 ≤ 2*(3795*Y) by omega)
  subst t
  rw [pow_one, isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    show sigma 1 p = p+1 by simpa [powerSum] using powerSum_eq_sigma pp 1] at balance
  rw [add_mul,mul_assoc 2] at gap
  rw [mul_add,mul_one] at balance
  have pos : 0 < 3795*Y*p := Nat.mul_pos (by omega) pp.pos
  have mono := properDivisors_mono (dvd_mul_right (3795*Y) p) pos
  rw [pow_one]
  obtain ⟨u,h,h'⟩ := cov E el (by omega)
  exact ⟨u,h.trans mono,h'⟩

private lemma lift_interval {Y q j : ℕ} (yp : 1 ≤ Y) (qp : q.Prime) (ql : 25 ≤ q)
    (nd : q.Coprime (3795*Y)) (cov : Covered (3795*Y).properDivisors 26 (3091*Y))
    (step : 2*q+26 ≤ 3091*Y) :
    Covered (3795*(Y*q^j)).properDivisors 26 (3091*(Y*q^j)) := by
  rw [← mul_assoc,← mul_assoc]
  exact cover_last (by omega) (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
    (dvd_mul_of_dvd_left (by decide) _) (by omega) (qp.coprime_iff_not_dvd.mp nd) cov step j

private lemma coprime_base {q : ℕ} (a b z : ℕ) (qp : q.Prime) (ql : 25 ≤ q) :
    q.Coprime (3795*R a b z) := by
  have ok (d : ℕ) (hd : 0 < d) (u : d < q) : q.Coprime d :=
    qp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt u (Nat.le_of_dvd hd h))
  have q5 := ok 5 (by decide) (by omega)
  have q11 := ok 11 (by decide) (by omega)
  have q13 := ok 23 (by decide) (by omega)
  have r := (((ok 3 (by decide) (by omega)).mul_right (q5.pow_right 1)).mul_right q11).mul_right q13
  exact r.mul_right (((q5.pow_right a).mul_right (q11.pow_right b)).mul_right (q13.pow_right z))

private lemma sigma_total {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : x = 23)
    (gp : g.Prime) (gl : 25 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (J a b * (x^i*(g^c*(k^f*(m^e*p^t))))) = S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,a+1),(11,b+1),(x,i),(g,c),(k,f),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,xp,gp,kp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 5)] at eq
  have d : S a b = powerSum 3 1 * powerSum 5 (a+1) * powerSum 11 (b+1) := rfl
  rw [fbase,d]
  simpa only [mul_assoc] using eq

private lemma excess_upper {a b x g k m p z c f e t : ℕ}
    (xp : x.Prime) (xl : x = 23)
    (gp : g.Prime) (gl : 25 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) - 2*(J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))) ≤ 3091 * R a b z * (g^c*(k^f*(m^e*p^t))) := by
  have br := bound_mul (bound_mul (sigma_bound 5 (a+1) 5 (by decide) (by decide) (by decide))
      (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by decide)))
    (bound_mul (sigma_bound x (z+1) 23 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 25 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 25 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 25 mp (by decide) (by omega)) (sigma_bound p t 25 pp (by decide) (by omega))))))
  subst x
  unfold J S
  rw [powerSum_eq_sigma (by decide : Nat.Prime 11),powerSum_eq_sigma (by decide : Nat.Prime 5)] at br
  rw [pow_add 5 a 1, pow_add 11 b 1] at br
  rw [mul_comm (11^b) (11^1),mul_comm (5^a) (5^1)] at br
  norm_num at br
  rw [mul_comm _ 291962880,mul_comm _ 494140625] at br
  rw [pow_succ 23 z, mul_comm (23^z) 23] at br ⊢
  norm_num [R,mul_assoc] at br ⊢
  rw [mul_left_comm (5^a) 11] at br
  rw [mul_left_comm (11^b) 23, mul_left_comm (5^a) 23] at br ⊢
  omega

private lemma too_large {a b x g k m p z c f e t : ℕ}
    (xp : x.Prime) (xl : x = 23)
    (gp : g.Prime) (gl : 170 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) ≤ 2*(J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))) := by
  have br := bound_mul (bound_mul (sigma_bound 5 (a+1) 5 (by decide) (by decide) (by decide))
      (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by decide)))
    (bound_mul (sigma_bound x (z+1) 23 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 170 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 170 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 170 mp (by decide) (by omega)) (sigma_bound p t 170 pp (by decide) (by omega))))))
  subst x
  unfold J S
  rw [powerSum_eq_sigma (by decide : Nat.Prime 11),powerSum_eq_sigma (by decide : Nat.Prime 5)] at br
  rw [pow_add 5 a 1, pow_add 11 b 1] at br
  rw [mul_comm (11^b) (11^1),mul_comm (5^a) (5^1)] at br
  norm_num at br
  rw [mul_comm _ 717843034480,mul_comm _ 1056540650000] at br
  rw [pow_succ 23 z, mul_comm (23^z) 23] at br ⊢
  norm_num [R,mul_assoc] at br ⊢
  rw [mul_left_comm (5^a) 11] at br
  rw [mul_left_comm (11^b) 23, mul_left_comm (5^a) 23] at br ⊢
  omega

private def smallTest (a b z g c : ℕ) : Bool :=
  let y := R a b z*g^c
  let s := S a b * powerSum 23 (z+1) * powerSum g c
  (decide (166 ≤ y) || decide (7590*y ≤ s) || decide (s+30 ≤ 7590*y)) &&
  (decide (8370 ≤ y*(g+2)) || (candidates 443).all fun k =>
    decide (k < g+2) || decide (8370 ≤ y*k) || decide (7590*(y*k) ≤ s*powerSum k 1) ||
      decide (s*powerSum k 1 + 30 ≤ 7590*(y*k)))

private abbrev SmallVerified : Prop := ∀ a ∈ List.range 2, ∀ b ∈ List.range 2, ∀ z ∈ List.range 2,
  ∀ g ∈ candidates 170, ∀ c ∈ [1,2], smallTest a b z g c = true

private theorem small_checked : SmallVerified := by decide +kernel

private lemma member_prime {p l : ℕ} (pp : p.Prime) (lo : 25 ≤ p) (hi : p < l) : p ∈ candidates l := by
  have cop : p.Coprime (Nat.factorial 24) := by
    rw [pp.coprime_iff_not_dvd, pp.dvd_factorial];omega
  rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
  exact ⟨⟨p-25,by omega,by omega⟩,cop⟩

private lemma small_ok {a b z g c : ℕ} (gp : g.Prime) (gl : 25 ≤ g) (gu : g < 170)
    (hc : 0 < c) (lo : R a b z*g^c < 399) (rr : R a b z < 25) : smallTest a b z g c = true := by
  have r : 1 ≤ R a b z := show 0 < 5^a*11^b*23^z by positivity
  have a1 : 5^a ≤ R a b z := (Nat.le_mul_of_pos_right _ (show 0 < 11^b by positivity)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 23^z by positivity))
  have b1 : 11^b ≤ R a b z := (Nat.le_mul_of_pos_left _ (show 0 < 5^a by positivity)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 23^z by positivity))
  have z1 : 23^z ≤ R a b z := Nat.le_mul_of_pos_left _ (show 0 < 5^a*11^b by positivity)
  have aa : a < 2 := by by_contra! h;exact (not_le_of_gt rr) ((Nat.pow_le_pow_right (by decide : 0 < 5) h).trans a1)
  have bb : b < 2 := by by_contra! h;exact (not_le_of_gt rr) ((show 25 ≤ 11^2 by decide).trans ((Nat.pow_le_pow_right (by decide : 0 < 11) h).trans b1))
  have zz : z < 2 := by by_contra! h;exact (not_le_of_gt rr) ((show 25 ≤ 23^2 by decide).trans ((Nat.pow_le_pow_right (by decide : 0 < 23) h).trans z1))
  have cc : c < 3 := by
    by_contra! h
    have gg := (Nat.pow_le_pow_left gl 3).trans (Nat.pow_le_pow_right gp.pos h)
    exact absurd ((Nat.mul_le_mul r gg).trans_lt lo) (by decide)
  exact small_checked a (List.mem_range.mpr aa) b (List.mem_range.mpr bb) z (List.mem_range.mpr zz)
    g (member_prime gp gl gu) c (by simp;omega)

private lemma strict_prefix {n d : ℕ} (hd : d ∣ n) (lt : d < n)
    (df : ∀ d ∈ n.properDivisors, d.Deficient) : sigma 1 d < 2*d := by
  have hh := df d (Nat.mem_properDivisors.mpr ⟨hd,lt⟩)
  rw [sigma_one_apply]
  have eq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=d)
  unfold Nat.Deficient at hh;omega

private lemma gap_three {y s : ℕ} (yp : 0 < y) (gap : s+30 ≤ 7590*y) :
    s*(780*y)^3 ≤ 2*(3795*y)*(780*y-1)^3 := by
  have up := Nat.mul_le_mul_right ((780*y)^3) gap
  generalize hv : 780*y-1 = v
  have hv' : 780*y = v+1 := by omega
  rw [hv'] at up ⊢
  have eq := congrArg (fun t : ℕ => t*(v+1)^3) hv'
  have eq' := congrArg (fun t : ℕ => t*v^3) hv'
  nlinarith only [up,eq,eq',Nat.zero_le (v^3),Nat.zero_le (v^2),Nat.zero_le v]

private lemma gap_two {y s : ℕ} (yp : 0 < y) (gap : s+30 ≤ 7590*y) :
    s*(780*y)^2 ≤ 2*(3795*y)*(780*y-1)^2 := by
  have up := Nat.mul_le_mul_right ((780*y)^2) gap
  generalize hv : 780*y-1 = v
  have hv' : 780*y = v+1 := by omega
  rw [hv'] at up ⊢
  have eq := congrArg (fun t : ℕ => t*(v+1)^2) hv'
  have eq' := congrArg (fun t : ℕ => t*v^2) hv'
  nlinarith only [up,eq,eq',Nat.zero_le (v^2),Nat.zero_le v]

private lemma lift_k {a b z g k m p c f e t E : ℕ}
    (gp : g.Prime) (gl : 25 ≤ g) (gu : g < 170) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : 3795*(R a b z*g^c)*(k^f*(m^e*p^t)) < 10^21)
    (df : ∀ d ∈ (3795*(R a b z*g^c)*(k^f*(m^e*p^t))).properDivisors, d.Deficient)
    (ep : 0 < E) (balance : sigma 1 (3795*(R a b z*g^c)*(k^f*(m^e*p^t))) = 2*(3795*(R a b z*g^c)*(k^f*(m^e*p^t)))+E) :
    3*k+26 ≤ 3091*(R a b z*g^c) := by
  let y := R a b z*g^c
  let s := S a b * powerSum 23 (z+1) * powerSum g c
  have rp : 1 ≤ R a b z := show 0 < 5^a*11^b*23^z by positivity
  have bg := gl.trans (Nat.le_self_pow hc.ne' g)
  have bk := (show 25 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have yp : 0 < y := Nat.mul_pos rp (pow_pos gp.pos c)
  by_contra! hl
  change 3091*y < 3*k+26 at hl
  have big : 780*y ≤ k := by omega
  have yt : y < 166 := by
    by_contra! h
    have huge := (Nat.mul_le_mul (Nat.mul_le_mul_left 3795 h) (Nat.mul_le_mul ((show 780*166 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 780*166 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 780*166 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))).trans_lt size
    exact absurd huge (by decide)
  have lo : R a b z*g^c < 399 := by exact yt.trans (by decide)
  have rr : R a b z < 25 := by have := (Nat.mul_le_mul_left (R a b z) bg).trans_lt lo;omega
  have test := small_ok gp gl gu hc lo rr
  simp only [smallTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  have sig : sigma 1 (3795*y) = s := by
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=0) (e:=0) (t:=0)
      (by decide : Nat.Prime 23) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc, prefix_eq] at h
    simpa only [y,s,pow_zero,isMultiplicative_sigma.map_one,mul_one,mul_assoc,
      powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma (by decide : Nat.Prime 23)] using h
  have less : s < 7590*y := by
    have more : 1 < k^f*(m^e*p^t) := by
      have l1 := one_lt_pow₀ mp.one_lt he.ne'
      have l2 := one_lt_pow₀ pp.one_lt ht.ne'
      exact one_lt_mul_of_lt_of_le (one_lt_pow₀ kp.one_lt hf.ne') (one_lt_mul_of_lt_of_le l1 l2.le).le
    have ds := strict_prefix (dvd_mul_right (3795*y) _) (lt_mul_of_one_lt_right (by omega) more) df
    rw [sig] at ds;omega
  have gap : s+30 ≤ 7590*y := by
    change s < 7590*(R a b z*g^c) at less
    exact test.1.resolve_left (by unfold s at less;unfold y at yt;omega)
  have eq : s * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*(3795*y) * (k^f*(m^e*p^t)) + E := by
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t)
      (by decide : Nat.Prime 23) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc,prefix_eq] at h
    rw [← mul_assoc 2] at balance
    simp only [mul_assoc] at balance h
    rw [h] at balance
    simpa only [y,s,mul_assoc,powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma (by decide : Nat.Prime 23)] using balance
  exact too_small3 (v:=780*y) (by omega) kp big mp (by omega) pp (by omega) (gap_three yp gap) ep eq

private lemma lift_m {a b z g k m p c f e t E : ℕ}
    (gp : g.Prime) (gl : 25 ≤ g) (gu : g < 170) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : 3795*(R a b z*g^c*k^f)*(m^e*p^t) < 10^21)
    (df : ∀ d ∈ (3795*(R a b z*g^c*k^f)*(m^e*p^t)).properDivisors, d.Deficient)
    (ep : 0 < E) (balance : sigma 1 (3795*(R a b z*g^c*k^f)*(m^e*p^t)) = 2*(3795*(R a b z*g^c*k^f)*(m^e*p^t))+E) :
    3*m+26 ≤ 3091*(R a b z*g^c*k^f) := by
  let y := R a b z*g^c*k^f
  let s := S a b * powerSum 23 (z+1) * powerSum g c * powerSum k f
  have rp : 1 ≤ R a b z := show 0 < 5^a*11^b*23^z by positivity
  have bg := gl.trans (Nat.le_self_pow hc.ne' g)
  have bk := (show 25 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have yp : 0 < y := Nat.mul_pos (Nat.mul_pos rp (pow_pos gp.pos c)) (pow_pos kp.pos f)
  by_contra! hl
  change 3091*y < 3*m+26 at hl
  have big : 780*y ≤ m := by omega
  have yt : y < 8370 := by
    by_contra! h
    have huge := (Nat.mul_le_mul (Nat.mul_le_mul_left 3795 h) (Nat.mul_le_mul ((show 780*8370 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 780*8370 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))).trans_lt size
    exact absurd huge (by decide)
  have lo : R a b z*g^c < 399 := by have := (Nat.mul_le_mul_left (R a b z*g^c) bk).trans_lt yt;omega
  have rr : R a b z < 25 := by have := (Nat.mul_le_mul_left (R a b z) bg).trans_lt lo;omega
  have test := small_ok gp gl gu hc lo rr
  simp only [smallTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  have sig : sigma 1 (3795*y) = s := by
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=0) (t:=0)
      (by decide : Nat.Prime 23) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc, prefix_eq] at h
    simpa only [y,s,pow_zero,isMultiplicative_sigma.map_one,mul_one,mul_assoc,
      powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma (by decide : Nat.Prime 23)] using h
  have less : s < 7590*y := by
    have more : 1 < m^e*p^t := by
      have l1 := one_lt_pow₀ mp.one_lt he.ne'
      have l2 := one_lt_pow₀ pp.one_lt ht.ne'
      exact one_lt_mul_of_lt_of_le l1 l2.le
    have ds := strict_prefix (dvd_mul_right (3795*y) _) (lt_mul_of_one_lt_right (by omega) more) df
    rw [sig] at ds;omega
  have gap : s+30 ≤ 7590*y := by
    have hf1 : f = 1 := by
      by_contra! h
      have kk := (Nat.pow_le_pow_left (by omega : 25 ≤ k) 2).trans (Nat.pow_le_pow_right kp.pos (by omega : 2 ≤ f))
      exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul rp bg) kk).trans_lt yt) (by decide)
    subst f
    have ku : k < 443 := by
      have l := (Nat.mul_le_mul_right (k^1) (Nat.mul_le_mul rp bg)).trans_lt yt
      rw [pow_one] at l;omega
    have small : R a b z*g^c*k < 8370 := by simpa only [pow_one,y] using yt
    have nk := (Nat.mul_le_mul_left (R a b z*g^c) kl).trans_lt small
    have good := List.all_eq_true.mp (test.2.resolve_left (not_le_of_gt nk)) k (member_prime kp (by omega) ku)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at good
    simp only [y,s,pow_one] at less ⊢
    exact good.resolve_left (by omega)
  have eq : s * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*(3795*y) * (m^e*p^t) + E := by
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t)
      (by decide : Nat.Prime 23) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc,prefix_eq] at h
    rw [← mul_assoc 2] at balance
    simp only [mul_assoc] at balance h
    rw [h] at balance
    simpa only [y,s,mul_assoc,powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma (by decide : Nat.Prime 23)] using balance
  exact too_small2 (v:=780*y) (by omega) mp big pp (by omega) (gap_two yp gap) ep eq


set_option maxHeartbeats 1600000 in
private lemma coverage {a b z g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 25 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (gu : g < 170) (E : ℕ) (df : ∀ d ∈ (J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, d.Deficient)
    (balance : sigma 1 (J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t))))) =
      2*(J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t)))) )+E)
    (el : 26 ≤ E) (eh : E ≤ 3091*R a b z*(g^c*(k^f*(m^e*p^t)))) :
    ∃ u ⊆ (J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, ∑ d ∈ u, d = E := by
  rw [← mul_assoc, prefix_eq] at size ⊢
  have rp : 1 ≤ R a b z := show 0 < 5^a*11^b*23^z by positivity
  have bg : 25 ≤ g^c := gl.trans (Nat.le_self_pow hc.ne' g)
  have bk : 25 ≤ k^f := (show 25 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have bm : 23 ≤ m^e := (show 23 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have ku := lift_k (a:=a) (b:=b) (z:=z) (c:=c) (f:=f) (e:=e) (t:=t) (E:=E)
    gp gl gu hc kp kl hf mp ml he pp pl ht (by simpa only [mul_assoc] using size)
    (by rw [← mul_assoc,prefix_eq] at df;simpa only [mul_assoc] using df) (by omega)
    (by rw [← mul_assoc,prefix_eq] at balance;simpa only [mul_assoc] using balance)
  have mu := lift_m (a:=a) (b:=b) (z:=z) (c:=c) (f:=f) (e:=e) (t:=t) (E:=E)
    gp gl gu hc kp kl hf mp ml he pp pl ht (by simpa only [mul_assoc] using size)
    (by rw [← mul_assoc,prefix_eq] at df;simpa only [mul_assoc] using df) (by omega)
    (by rw [← mul_assoc,prefix_eq] at balance;simpa only [mul_assoc] using balance)
  have vg := Nat.mul_le_mul rp bg
  have vk := Nat.mul_le_mul vg bk
  have vm := Nat.mul_le_mul vk bm
  have c1 := lift_interval (j:=c) rp gp gl (coprime_base a b z gp gl) (base_cov a b z) (by omega)
  have c2 := lift_interval (j:=f) (by omega : 1 ≤ R a b z*g^c) kp (by omega)
    (by rw [← mul_assoc]; exact (coprime_base a b z kp (by omega)).mul_right (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c)) c1 (by omega)
  have c3 := lift_interval (j:=e) (by omega : 1 ≤ R a b z*g^c*k^f) mp (by omega)
    (by rw [← mul_assoc,← mul_assoc]; exact ((coprime_base a b z mp (by omega)).mul_right (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f)) c2 (by omega)
  have cp : p.Coprime (3795*(R a b z*g^c*k^f*m^e)) := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact (((coprime_base a b z pp (by omega)).mul_right (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e)
  by_cases last : 2*p+26 ≤ 3091*(R a b z*g^c*k^f*m^e)
  · have c4 := lift_interval (j:=t) (by omega : 1 ≤ R a b z*g^c*k^f*m^e) pp (by omega) cp c3 last
    simpa only [mul_assoc] using c4 E el (by simpa only [mul_assoc] using eh)
  have small : R a b z*g^c*k^f*m^e < 16000000 := by
    by_contra! h
    have large : 1300*16000000 ≤ p := by omega
    have no := (Nat.mul_le_mul (Nat.mul_le_mul_left 3795 h)
      (large.trans (Nat.le_self_pow ht.ne' p))).trans_lt (show 3795*(R a b z*g^c*k^f*m^e)*p^t < 10^21 by simpa only [mul_assoc] using size)
    exact absurd no (by decide)
  let A := 3795*(R a b z*g^c*k^f*m^e)
  have ne : sigma 1 (p^t) ≠ 0 := (lt_of_lt_of_le (pow_pos pp.pos t) (sigma_ge p t pp)).ne'
  have eq : sigma 1 A * sigma 1 (p^t) =
      (S a b * (sigma 1 (23^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))) * sigma 1 (p^t) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right t)]
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t)
      (by decide : Nat.Prime 23) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc, prefix_eq] at h
    simpa only [A,mul_assoc] using h
  have d6 : 6 ∣ sigma 1 A := by
    rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ne) eq]
    by_cases az : a = 0
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [az];decide) _) _) _)
    by_cases bz : b = 0
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [bz];decide) _) _)
    by_cases zz : z = 0
    · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by rw [zz,powerSum_eq_sigma (by decide : Nat.Prime 23)];decide) _) _)
    have r : 1265 ≤ R a b z := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_self_pow az 5) (Nat.le_self_pow bz 11)) (Nat.le_self_pow zz 23)
    have no := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r (gl.trans (Nat.le_self_pow hc.ne' g)))
      ((by omega : 25 ≤ k).trans (Nat.le_self_pow hf.ne' k))) ((by omega : 27 ≤ m).trans (Nat.le_self_pow he.ne' m))).trans_lt small
    exact absurd no (by decide)
  rw [← mul_assoc, prefix_eq] at df balance
  have res := last_interval vm pp ht (by omega) (by simpa only [mul_assoc] using size)
    (by simpa only [mul_assoc] using df) (by simpa only [mul_assoc] using balance) cp d6 c3 el
  simpa only [mul_assoc] using res

set_option maxHeartbeats 1200000 in
private lemma certify {a b z g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 25 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (hw : (J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t))))).Weird)
    (df : ∀ d ∈ (J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, d.Deficient) (ok : Verified) : False := by
  have xp : Nat.Prime 23 := by decide
  let n := J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t))))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = S a b * (sigma 1 (23^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := sigma_total xp rfl gp gl kp kl mp ml pp pl
  have cut : g < 170 := by
    by_contra! h
    rw [eq] at ab
    exact not_le_of_gt ab (too_large xp rfl gp h kp kl mp ml pp pl)
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ 3091 * R a b z * ((g^c*(k^f*(m^e*p^t)))) := by
    unfold E
    rw [eq]
    exact excess_upper xp rfl gp (by omega) kp kl mp ml pp pl
  by_cases L : 26 ≤ E
  · exact coverage gp gl hc kp kl hf mp ml he pp pl ht size cut E df (by change sigma 1 n = 2*n+E; unfold E;omega) L bound
  have d4 : 4 ∣ sigma 1 n := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have oddJ : Odd (J a b) := (by decide : Odd 165).mul (((by decide : Odd 5).pow).mul ((by decide : Odd 11).pow))
  have odd : Odd n := oddJ.mul (((xp.odd_of_ne_two (by omega)).pow).mul (((gp.odd_of_ne_two (by omega)).pow).mul
    (((kp.odd_of_ne_two (by omega)).pow).mul
    (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow)))))
  have jb0 := jb a b
  have member (v : ℕ) (dv : v ∣ J a b) (lt : v < J a b) : v ∈ n.properDivisors := by
    have pos : 0 < (23^(z+1)*(g^c*(k^f*(m^e*p^t)))) := by
      have := xp.pos;have := gp.pos; have := kp.pos; have := mp.pos; have := pp.pos; positivity
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ pos)⟩
  by_cases h6 : E = 6
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,5},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h6]; decide
  by_cases h14 : E = 14
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{3,11},Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 11 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h14]; decide
  by_cases h18 : E = 18
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{3,15},Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 15 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h18]; decide
  have em : E ∈ [2,10,22] := by
    obtain ⟨w,hw⟩ := odd
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold E
    omega
  exfalso
  apply scan_excludes xp (Nat.succ_pos z) gp gl hc kp kl hf mp ml he pp pl ht size rfl cut ok em
  rw [← eq, mul_assoc 2]
  change sigma 1 n = 2*n+E
  unfold E;omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddTwentyThreeFourMore

open OddTwentyThreeFourMore

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have variablePower (w : ℕ × ℕ) (p l : ℕ) (hw : p = w.1) (he : l ≤ w.2) : ∃ a, w = (p,a+l) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he
    exact ⟨a,Prod.ext hw.symm (ha.trans (add_comm _ _))⟩
  intro closes xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(g,c),(k,f),(m,e),(p,t)] =>
    obtain ⟨gl,gt,gp,go,hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h7 hs =>
    cases hs with | cons hx hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    obtain ⟨a,rfl⟩ := variablePower _ 5 1 h5.2.1 h5.2.2.1
    obtain ⟨b,rfl⟩ := variablePower _ 11 1 h7.2.1 h7.2.2.1
    obtain ⟨z,rfl⟩ := variablePower _ 23 1 hx.2.1 hx.2.2.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^1*(5^(a+1)*(11^(b+1)*(23^(z+1)*(g^c*(k^f*(m^e*p^t)))))) =
        J a b * (23^(z+1)*(g^c*(k^f*(m^e*p^t)))) := by
      rw [fbase];simp only [mul_assoc]
    rw [pack]
    intro size weird defic
    exact certify gp gl hc kp kl hf mp ml he pp pl ht size weird defic checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hl

