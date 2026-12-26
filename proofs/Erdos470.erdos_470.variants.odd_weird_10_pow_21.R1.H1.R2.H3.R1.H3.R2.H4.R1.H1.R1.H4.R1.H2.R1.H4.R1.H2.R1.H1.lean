import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @para1lel
/-
# Eight prime factors beginning with 3¹² and 5, without 7

Sort the prime factors. The two hypotheses cover third prime 13 and
every third prime at least 19. For y = 11 or 17, lift [23,4234] from
sums of proper divisors of 3⁴·5·y to the full number. The size bound
controls each of the next five primes. Ordered geometric bounds show
that the excess is at most the upper endpoint of the lifted interval.

The small gaps are {2,7,22} for y = 11 and {2,7,11} for y = 17. If
J is the product of the first three prime powers and z is the remaining
product, then σ(J) divides 2Jz+E and Jz < 10²¹. Project this congruence
using a modular inverse, also excluding σ(J) > 2J+E since σ(z) ≥ z.
Repeating the projection after including one more prime power eliminates
all cases, without needing to determine the parity of σ(z).

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace TwelveFiveEight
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


private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p) (hC : 1 ≤ C)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hpC : p * C + p = p * (C + 1) := by ring
  have hCp : C + p - 1 + 1 = C + p := Nat.sub_add_cancel (by omega)
  have hpC_pos : 1 ≤ p * C := Nat.mul_pos hp hC
  have hT : C + p - 1 ≤ T := by omega
  have hres := residues_of_cover hp hnd hT hcov
  exact cover_mul_pow hm hp hres hcov (by omega) e

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private abbrev B (y : ℕ) : ℕ := 405*y
private abbrev T : ℕ := 4234
private abbrev starters : List ℕ := [11,17]

private lemma covered_base {y : ℕ} (hy : y ∈ starters) : Covered (B y).properDivisors 23 T := by
  simp [starters] at hy
  rcases hy with rfl|rfl
  · have cv : Covered (B 11).properDivisors 23 4234 :=
      checkDivSet_sound (specs := [(3,4),(5,1),(11,1)])
        (prefLen := 12) (targetSum := 4257) (by decide +kernel)
    exact fun x lo hi => cv x lo (hi.trans (by decide))
  · have cv : Covered (B 17).properDivisors 23 6160 :=
      checkDivSet_sound (specs := [(3,4),(5,1),(17,1)])
        (prefLen := 12) (targetSum := 6183) (by decide +kernel)
    exact fun x lo hi => cv x lo (hi.trans (by decide))

private lemma factors {y : ℕ} (hy : y ∈ starters) : y.Prime ∧ 11 ≤ y ∧ y ≤ 17 := by
  simp [starters] at hy
  rcases hy with rfl|rfl <;> decide

private lemma base_res {y : ℕ} (hy : y ∈ starters) :
    Residues (B y) 3 100 ∧ Residues (B y) 5 100 ∧ Residues (B y) y 250 := by
  simp [starters] at hy
  rcases hy with rfl|rfl <;>
    exact ⟨checkResidues_sound (ds := [1,5]) (by decide +kernel),
      checkResidues_sound (ds := [1,3,9]) (by decide +kernel),
      checkResidues_sound (ds := [1,3,5,9,15,27,45,81]) (by decide +kernel)⟩

private lemma grow {y X p A : ℕ} (hy : y ∈ starters) (xp : 0 < X) (hp : 0 < p)
    (res : Residues (B y) p A) (size : p*23 + A ≤ T+1)
    (cov : Covered (B y*X).properDivisors 23 (T*X)) (e : ℕ) :
    Covered (B y*(X*p^e)).properDivisors 23 (T*(X*p^e)) := by
  have pos : 0 < B y*X := Nat.mul_pos (by unfold B; have := (factors hy).1.pos;positivity) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_right (B y) X) pos res) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e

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
  (List.range' 13 (limit-13)).filter fun x => Nat.gcd x (Nat.factorial 12) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^9*p^d) && (List.range' 1 8).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def fixedN (y a h : ℕ) : ℕ := B y * (6561 * 5^a * y^h)
private def fixedS (y a h : ℕ) : ℕ := 797161 * (powerSum 5 (a+1) * powerSum y (h+1))

private def checkPrefix (y J S E : ℕ) : Bool :=
  quick J S E || decide (2*J+E < S) || scan J S (y+2) 4 510 fun n s _ => quick n s E

private def branchTest (y a h E : ℕ) : Bool :=
  decide (10^21 ≤ fixedN y a h * 13^5) || checkPrefix y (fixedN y a h) (fixedS y a h) E

private def gaps (y : ℕ) : List ℕ := if y = 11 then [2,7,22] else [2,7,11]

private abbrev Verified : Prop :=
  ∀ y ∈ starters, ∀ a : Fin 12, ∀ h : Fin 8, ∀ E ∈ gaps y, branchTest y a.val h.val E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 13 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 12) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-13, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 9 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 8 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)

private lemma base_lower (a h : ℕ) {y : ℕ} (hy : y ∈ starters) : 29229255 ≤ fixedN y a h := by
  have := (factors hy).1.pos
  have ha : 1 ≤ 5^a := by apply Nat.succ_le_of_lt; positivity
  have hc : 1 ≤ y^h := by apply Nat.succ_le_of_lt; positivity
  exact Nat.mul_le_mul (show 4455 ≤ B y by unfold B;have := (factors hy).2.1;omega)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6561 ha) hc)

private lemma not_in_base (a h : ℕ) {y : ℕ} (hy : y ∈ starters) (p : ℕ)
    (pp : p.Prime) (hp : y < p) : p.Coprime (fixedN y a h) := by
  have yl := (factors hy).2.1
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ y) : p.Coprime q :=
    pp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt (hq.trans_lt hp) (Nat.le_of_dvd pos h))
  have c₃ := f 3 (by decide) (by omega)
  have c₅ := f 5 (by decide) (by omega)
  have cy := f y (by omega) (by omega)
  have base : p.Coprime (B y) := ((c₃.pow_right 4).mul_right c₅).mul_right cy
  exact base.mul_right (((c₃.pow_right 8).mul_right (c₅.pow_right a)).mul_right (cy.pow_right h))

private def divisors (y : ℕ) : List ℕ := sortDivisors [1,3,5,9,15,y]

private lemma small_sum {y : ℕ} (hy : y ∈ starters) (E : ℕ) (sm : E < 23)
    (left : E ∉ gaps y) : ∃ t ⊆ (B y).properDivisors, ∑ d ∈ t, d = E := by
  have test : ∀ y ∈ starters, ∀ e : Fin 23, e.val ∉ gaps y →
      (subsetMask (divisors y)).testBit e.val = true := by decide +kernel
  have sorted : ∀ y ∈ starters, strictlyInc (divisors y) = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (strictlyInc_nodup (sorted y hy)) (test y hy ⟨E,sm⟩ left)
  refine ⟨t,?_,hs⟩
  intro d hd
  have valid : ∀ y ∈ starters, ∀ v ∈ divisors y, B y % v = 0 ∧ v < B y := by decide +kernel
  have dv := valid y hy d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero dv.1,dv.2⟩

private lemma exponents {y a h : ℕ} (hy : y ∈ starters) (bound : fixedN y a h * 13^5 < 10^21) :
    a < 12 ∧ h < 8 := by
  have yl := (factors hy).2.1
  have u : 29229255 * (5^a * y^h) * 13^5 < 10^21 := by
    rw [show fixedN y a h = (B y * 6561) * (5^a * y^h) by unfold fixedN;ring] at bound
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 29229255 ≤ B y * 6561 by unfold B;omega))).trans_lt bound
  have ha : 0 < 5^a := by positivity
  have hh : 0 < y^h := by positivity
  have small : 5^a * y^h < 92143668 := by omega
  constructor
  · by_contra! bad
    have := (Nat.pow_le_pow_right (by decide : 0 < 5) bad).trans (Nat.le_mul_of_pos_right _ hh)
    omega
  · by_contra! bad
    have := ((Nat.pow_le_pow_right (by decide : 0 < 11) bad).trans (Nat.pow_le_pow_left yl h)).trans (Nat.le_mul_of_pos_left _ ha)
    omega

private lemma sigma_total {y a h r x g k m j i c f e : ℕ} (yp : y.Prime) (yl : 11 ≤ y)
    (rp : r.Prime) (rl : y+2 ≤ r)
    (xp : x.Prime) (xl : r+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) :
    sigma 1 (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e))))) = (fixedS y a h * (sigma 1 (r^j)*(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))))) := by
  let l : List (ℕ × ℕ) := [(3,12),(5,a+1),(y,h+1),(r,j),(x,i),(g,c),(k,f),(m,e)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,yp,rp,xp,gp,kp,mp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 5),
    powerSum_eq_sigma yp] at eq
  have hn : (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e))))) = 3^12*(5^(a+1)*(y^(h+1)*(r^j*(x^i*(g^c*(k^f*m^e)))))) := by unfold fixedN B;ring
  rw [hn, eq]
  change 797161 * (powerSum 5 (a+1) * (powerSum y (h+1) * (sigma 1 (r^j)*(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))))) = _
  unfold fixedS
  simp only [mul_assoc]

private lemma prefix_bound (a h v : ℕ) {y : ℕ} (yp : y.Prime) (yl : v ≤ y) (vp : 1 ≤ v) :
    fixedS y a h * (531441 * (4 * (v-1))) ≤ fixedN y a h * (797161 * (5 * v)) := by
  have bound := bound_mul (show 797161*531441 ≤ 531441*797161 by decide)
    (bound_mul (sigma_bound 5 (a+1) 5 (by decide) (by decide) (by decide))
      (sigma_bound y (h+1) v yp vp yl))
  rw [powerSum_eq_sigma (by decide : Nat.Prime 5), powerSum_eq_sigma yp] at bound
  have hn : 531441 * (5^(a+1) * y^(h+1)) = fixedN y a h := by unfold fixedN B;ring
  rw [hn] at bound
  exact bound

private lemma excess_upper {y a h r x g k m j i c f e : ℕ} (hy : y ∈ starters)
    (rp : r.Prime) (rl : y+2 ≤ r)
    (xp : x.Prime) (xl : r+2 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) :
    (fixedS y a h * (sigma 1 (r^j)*(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))))) - 2 * (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e))))) ≤ T * ((6561 * 5^a * y^h) * (r^j*(x^i*(g^c*(k^f*m^e))))) := by
  obtain ⟨yp,yl,yu⟩ := factors hy
  simp [starters] at hy
  rcases hy with rfl|rfl
  · have bound := bound_mul (prefix_bound a h 11 yp (by decide) (by decide))
      (bound_mul (sigma_bound r j 13 rp (by decide) (by omega))
        (bound_mul (sigma_bound x i 15 xp (by decide) (by omega))
        (bound_mul (sigma_bound g c 17 gp (by decide) (by omega))
        (bound_mul (sigma_bound k f 19 kp (by decide) (by omega))
        (sigma_bound m e 21 mp (by decide) (by omega))))))
    unfold fixedN B at *
    rw [mul_assoc (405*11)] at bound ⊢
    norm_num [T] at bound ⊢
    omega
  · have bound := bound_mul (prefix_bound a h 17 yp (by decide) (by decide))
      (bound_mul (sigma_bound r j 19 rp (by decide) (by omega))
        (bound_mul (sigma_bound x i 21 xp (by decide) (by omega))
        (bound_mul (sigma_bound g c 23 gp (by decide) (by omega))
        (bound_mul (sigma_bound k f 25 kp (by decide) (by omega))
        (sigma_bound m e 27 mp (by decide) (by omega))))))
    unfold fixedN B at *
    rw [mul_assoc (405*17)] at bound ⊢
    norm_num [T] at bound ⊢
    omega
set_option maxHeartbeats 1400000 in
private lemma coverage {y a h r x g k m j i c f e : ℕ} (hy : y ∈ starters)
    (rp : r.Prime) (rl : y+2 ≤ r) (hj : 0 < j)
    (xp : x.Prime) (xl : r+2 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (size : (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e))))) < 10^21) :
    Covered (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e))))).properDivisors 23 (T*((6561 * 5^a * y^h)*(r^j*(x^i*(g^c*(k^f*m^e)))))) := by
  obtain ⟨yp,yl,yu⟩ := factors hy
  have base := base_lower a h hy
  have L0 : 13 ≤ r^j := (show 13 ≤ r by omega).trans (Nat.le_self_pow hj.ne' r)
  have L1 : 15 ≤ x^i := (show 15 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L2 : 17 ≤ g^c := (show 17 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L3 : 19 ≤ k^f := (show 19 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L4 : 21 ≤ m^e := (show 21 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have C0 : Covered (fixedN y a h).properDivisors 23 (T*(6561 * 5^a * y^h)) := by
    obtain ⟨res3,res5,resY⟩ := base_res hy
    have c₃ := grow (X:=1) hy (by decide) (by decide) res3 (by decide) (by simpa using covered_base hy) 8
    have c₅ := grow hy (by positivity) (by decide) res5 (by decide) c₃ a
    have cy := grow hy (by positivity) yp.pos resY (by unfold T;omega) c₅ h
    simpa only [one_mul,fixedN, show 3^8 = (6561 : ℕ) by decide] using cy
  have P0 : 0 < fixedN y a h := by omega
  have V0 : 6561 ≤ (6561 * 5^a * y^h) := by
    have := yp.pos
    have ha : 0 < 5^a := by positivity
    exact (Nat.le_mul_of_pos_right 6561 ha).trans (Nat.le_mul_of_pos_right _ (pow_pos yp.pos _))
  have ub0 : r < 510 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul ((show 510 ≤ r by omega).trans (Nat.le_self_pow hj.ne' r)) (Nat.mul_le_mul ((show 510 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)) (Nat.mul_le_mul ((show 510 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 510 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show 510 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))))))).trans_lt size
    exact absurd no (by decide)
  have D0 := (not_in_base a h hy r rp (by omega))
  have C1 := cover_mul_fresh_pow P0 rp.pos (by decide : 1 ≤ 23)
    (rp.coprime_iff_not_dvd.mp D0) C0 (by unfold T; omega) j
  have P1 := Nat.mul_pos P0 (pow_pos rp.pos j)
  have V1 := Nat.mul_le_mul V0 L0
  have ub1 : x < 1274 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul ((show 1274 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)) (Nat.mul_le_mul ((show 1274 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 1274 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show 1274 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))))))).trans_lt size
    exact absurd no (by decide)
  have D1 := ((not_in_base a h hy x xp (by omega)).mul_right
      (((Nat.coprime_primes xp rp).mpr (by omega)).pow_right j))
  have C2 := cover_mul_fresh_pow P1 xp.pos (by decide : 1 ≤ 23)
    (xp.coprime_iff_not_dvd.mp D1) C1 (by unfold T; simp only [mul_assoc] at V1 ⊢; omega) i
  have P2 := Nat.mul_pos P1 (pow_pos xp.pos i)
  have V2 := Nat.mul_le_mul V1 L1
  have ub2 : g < 5599 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul ((show 5599 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 5599 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show 5599 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))))))).trans_lt size
    exact absurd no (by decide)
  have D2 := (((not_in_base a h hy g gp (by omega)).mul_right
      (((Nat.coprime_primes gp rp).mpr (by omega)).pow_right j)).mul_right
      (((Nat.coprime_primes gp xp).mpr (by omega)).pow_right i))
  have C3 := cover_mul_fresh_pow P2 gp.pos (by decide : 1 ≤ 23)
    (gp.coprime_iff_not_dvd.mp D2) C2 (by unfold T; simp only [mul_assoc] at V2 ⊢; omega) c
  have P3 := Nat.mul_pos P2 (pow_pos gp.pos c)
  have V3 := Nat.mul_le_mul V2 L2
  have ub3 : k < 101590 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul ((show 101590 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show 101590 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))))))).trans_lt size
    exact absurd no (by decide)
  have D3 := ((((not_in_base a h hy k kp (by omega)).mul_right
      (((Nat.coprime_primes kp rp).mpr (by omega)).pow_right j)).mul_right
      (((Nat.coprime_primes kp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c))
  have C4 := cover_mul_fresh_pow P3 kp.pos (by decide : 1 ≤ 23)
    (kp.coprime_iff_not_dvd.mp D3) C3 (by unfold T; simp only [mul_assoc] at V3 ⊢; omega) f
  have P4 := Nat.mul_pos P3 (pow_pos kp.pos f)
  have V4 := Nat.mul_le_mul V3 L3
  have ub4 : m < 543181688 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 ((show 543181688 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))))))).trans_lt size
    exact absurd no (by decide)
  have D4 := (((((not_in_base a h hy m mp (by omega)).mul_right
      (((Nat.coprime_primes mp rp).mpr (by omega)).pow_right j)).mul_right
      (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f))
  have C5 := cover_mul_fresh_pow P4 mp.pos (by decide : 1 ≤ 23)
    (mp.coprime_iff_not_dvd.mp D4) C4 (by unfold T; simp only [mul_assoc] at V4 ⊢; omega) e
  simpa only [mul_assoc] using C5

private lemma scan_excludes {y a h r x g k m j i c f e E : ℕ} (hy : y ∈ starters)
    (rp : r.Prime) (rl : y+2 ≤ r) (hj : 0 < j)
    (_xp : x.Prime) (xl : r+2 ≤ x) (hi : 0 < i)
    (_gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (_kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (_mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (size : (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e))))) < 10^21) (ok : Verified) (ex : E ∈ gaps y)
    (eq : (fixedS y a h * (sigma 1 (r^j)*(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))))) = 2*(fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e)))))+E) : False := by
  have base := base_lower a h hy
  have yl := (factors hy).2.1
  have L0 : 13 ≤ r^j := (show 13 ≤ r by omega).trans (Nat.le_self_pow hj.ne' r)
  have L1 : 13 ≤ x^i := (show 13 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L2 : 13 ≤ g^c := (show 13 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L3 : 13 ≤ k^f := (show 13 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L4 : 13 ≤ m^e := (show 13 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have sz0 := (Nat.mul_le_mul_left (fixedN y a h) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt size
  obtain ⟨a0,h0⟩ := exponents hy sz0
  have test0 := ok y hy ⟨a,a0⟩ ⟨h,h0⟩ E ex
  simp only [branchTest,checkPrefix,Bool.or_eq_true,decide_eq_true_eq] at test0
  have test0 := test0.resolve_left (not_le_of_gt sz0)
  have jp0 : 0 < fixedN y a h := by omega
  rcases test0 with (fast|big)|test0
  · apply quick_ok (s:=(sigma 1 (r^j)*(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))))) fast jp0 size
    simpa only [mul_assoc] using eq
  · have bigger (d : ℕ) : d ≤ sigma 1 d := by
      have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
      rw [sigma_one_apply];omega
    have pos : 0 < (r^j*(x^i*(g^c*(k^f*m^e)))) := by positivity
    have h := (Nat.mul_lt_mul_of_pos_right big pos).trans_le
      (Nat.mul_le_mul_left (fixedS y a h) (Nat.mul_le_mul (bigger (r^j)) (Nat.mul_le_mul (bigger (x^i)) (Nat.mul_le_mul (bigger (g^c)) (Nat.mul_le_mul (bigger (k^f)) (bigger (m^e)))))))
    rw [add_mul,eq, mul_assoc 2] at h
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right E pos)) (Nat.lt_of_add_lt_add_left h)
  have ub0 : r < 510 := by
    by_contra! bad
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul ((show 510 ≤ r by omega).trans (Nat.le_self_pow hj.ne' r)) (Nat.mul_le_mul ((show 510 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)) (Nat.mul_le_mul ((show 510 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 510 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show 510 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))))))).trans_lt size
    exact absurd no (by decide)
  have small : fixedN y a h * r^j * (x^i*(g^c*(k^f*m^e))) < 10^21 := by simpa only [mul_assoc] using size
  have size1 : fixedN y a h * r^j * r^4 < 10^21 := by
    have h := (Nat.mul_le_mul ((show r ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)) (Nat.mul_le_mul ((show r ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show r ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show r ≤ m by omega).trans (Nat.le_self_pow he.ne' m)))))
    have h' : r^4 ≤ x^i*(g^c*(k^f*m^e)) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small
  have test1 := scan_ok test0 rp (by omega) rl ub0 hj size1
  have jp1 := Nat.mul_pos jp0 (pow_pos rp.pos j)
  apply quick_ok (s:=(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))) test1 jp1 small
  simpa only [mul_assoc] using eq

set_option maxHeartbeats 1200000 in
private lemma certify {y a h r x g k m j i c f e : ℕ} (hy : y ∈ starters)
    (rp : r.Prime) (rl : y+2 ≤ r) (hj : 0 < j)
    (xp : x.Prime) (xl : r+2 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (size : (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e))))) < 10^21) (hw : (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e))))).Weird)
    (ok : Verified) : False := by
  obtain ⟨yp,yl,_⟩ := factors hy
  let n := (fixedN y a h * (r^j*(x^i*(g^c*(k^f*m^e)))))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = (fixedS y a h * (sigma 1 (r^j)*(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))))) := sigma_total yp yl rp rl xp xl gp gl kp kl mp ml
  have cv := coverage hy rp rl hj xp xl hi gp gl hc kp kl hf mp ml he size
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ T*((6561 * 5^a * y^h)*(r^j*(x^i*(g^c*(k^f*m^e))))) := by
    unfold E
    rw [eq]
    exact excess_upper hy rp rl xp xl gp gl kp kl mp ml
  by_cases L : 23 ≤ E
  · exact cv E L bound
  have dv : B y ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have avoid : E ∉ gaps y := by
    intro ex
    apply scan_excludes hy rp rl hj xp xl hi gp gl hc kp kl hf mp ml he size ok ex
    rw [← eq]
    change sigma 1 n = 2*n+E
    unfold E;omega
  obtain ⟨D,hD,hs⟩ := small_sum hy E (by omega) avoid
  exact ⟨D,Finset.Subset.trans hD (properDivisors_mono dv ha.pos),hs⟩

private lemma length_eight (l : List ℕ) (h : l.length = 8) :
    ∃ a b c d e f g i, l = [a,b,c,d,e,f,g,i] := by
  cases l with
  | nil => cases h
  | cons a l =>
  cases l with
  | nil => cases h
  | cons b l =>
  cases l with
  | nil => cases h
  | cons c l =>
  cases l with
  | nil => cases h
  | cons d l =>
  cases l with
  | nil => cases h
  | cons e l =>
  cases l with
  | nil => cases h
  | cons f l =>
  cases l with
  | nil => cases h
  | cons g l =>
  cases l with
  | nil => cases h
  | cons i l =>
  cases l with
  | nil => exact ⟨a,b,c,d,e,f,g,i,rfl⟩
  | cons z l => simp at h

private lemma first_two {w u y r x g k m : ℕ}
    (ord : [w,u,y,r,x,g,k,m].Pairwise (· < ·))
    (prop : ∀ t ∈ [w,u,y,r,x,g,k,m], Nat.Prime t ∧ Odd t)
    (min : 3 ∈ [w,u,y,r,x,g,k,m] ∧ 5 ∈ [w,u,y,r,x,g,k,m] ∧ 7 ∉ [w,u,y,r,x,g,k,m]) :
    w = 3 ∧ u = 5 := by
  have ow := prop w (by simp)
  have ou := prop u (by simp)
  have wo : 2 < w := by
    obtain ⟨i,hi⟩ := ow.2
    have := ow.1.one_lt
    omega
  have head {a b : ℕ} {t : List ℕ} (s : List.Pairwise (· < ·) (a :: t)) (hb : b ∈ a :: t) : a ≤ b := by
    rcases List.mem_cons.mp hb with h | h
    · exact h.ge
    · exact (List.pairwise_cons.mp s).1 _ h |>.le
  obtain ⟨m3,m5,no7⟩ := min
  have ew : w = 3 := le_antisymm (head ord m3) wo
  have s1 := (List.pairwise_cons.mp ord).2
  have lo1 := (List.pairwise_cons.mp ord).1 u (by simp)
  have hi1 := head s1 ((List.mem_cons.mp m5).resolve_left (by omega))
  obtain ⟨i,hi⟩ := ou.2
  have su : u ≠ 7 := by intro hu;apply no7;rw [hu];simp
  exact ⟨ew,by omega⟩

private lemma odd_prime_factor {n p : ℕ} (ho : Odd n) (hp : Nat.Prime p) (hd : p ∣ n) : Odd p := by
  apply hp.odd_of_ne_two
  intro h
  rw [h] at hd
  obtain ⟨v,hv⟩ := ho
  omega

private lemma sorted_factors {n : ℕ} (hodd : Odd n) (nz : n ≠ 0) (hc : n.primeFactors.card = 8)
    (h3 : 3 ∣ n) (h7 : ¬7 ∣ n) (h5 : 5 ∣ n) :
    ∃ L : List ℕ, L.length = 8 ∧
      (3 ∈ L ∧ 5 ∈ L ∧ 7 ∉ L) ∧
      L.Pairwise (· < ·) ∧
      (∀ x ∈ L, Nat.Prime x ∧ Odd x ∧ 0 < n.factorization x) ∧
      (L.map fun x => x ^ n.factorization x).prod = n := by
  let l := n.primeFactors.sort (· ≤ ·)
  have ord : l.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  have len : l.length = 8 := by unfold l; rw [Finset.length_sort,hc]
  have prop : ∀ x ∈ l, Nat.Prime x ∧ Odd x ∧ 0 < n.factorization x := by
    intro x hx
    obtain ⟨xp,xd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort (· ≤ ·)).mp hx)
    have xo := odd_prime_factor hodd xp xd
    exact ⟨xp,xo,(xp.pow_dvd_iff_le_factorization nz).mp (by simpa using xd : x^1 ∣ n)⟩
  have prod : (l.map fun x => x ^ n.factorization x).prod = n := by
    rw [← List.prod_toFinset _ ord.nodup]
    have h : l.toFinset = n.primeFactors := by ext; simp only [List.mem_toFinset,l,Finset.mem_sort]
    rw [h]
    have eq := Nat.prod_factorization_pow_eq_self nz
    rw [Finsupp.prod] at eq
    have sp : n.factorization.support = n.primeFactors := by simp
    rw [sp] at eq
    exact eq
  have min : 3 ∈ l ∧ 5 ∈ l ∧ 7 ∉ l := by
    have hm (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : q ∈ l :=
      (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hq,hd,nz⟩)
    exact ⟨hm 3 (by decide) h3, hm 5 (by decide) h5,
      fun h => h7 (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort _).mp h))⟩
  exact ⟨l,len,min,ord,prop,prod⟩

private lemma extract {n : ℕ} (hodd : Odd n) (nz : n ≠ 0) (hc : n.primeFactors.card = 8)
    (h3 : 3 ∣ n) (h7 : ¬7 ∣ n) (h5 : 5 ∣ n) :
    ∃ y r x g k m : ℕ,
      let L := [3,5,y,r,x,g,k,m]
      L.Pairwise (· < ·) ∧
      (∀ x ∈ L, Nat.Prime x ∧ Odd x ∧ 0 < n.factorization x) ∧
      (L.map fun x => x ^ n.factorization x).prod = n := by
  obtain ⟨l,len,min,ord,prop,prod⟩ := sorted_factors hodd nz hc h3 h7 h5
  obtain ⟨w,u,y,r,x,g,k,m,eq⟩ := length_eight l len
  rw [eq] at ord prop prod min
  obtain ⟨ew,eu⟩ := first_two ord (fun t ht => ⟨(prop t ht).1, (prop t ht).2.1⟩) min
  subst w u
  exact ⟨y,r,x,g,k,m,ord,prop,prod⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end TwelveFiveEight

open TwelveFiveEight

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1
  intro closes assumptions n size hodd ha dd h3 hc h5 h7 f3
  by_contra h
  have weird : n.Weird := ⟨ha,h⟩
  obtain ⟨y,r,x,g,k,m,ord,prop,prod⟩ := extract hodd ha.pos.ne' hc h3 h7 h5
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,f3] at prod
  have b5 := (prop 5 (by simp)).2.2
  have ⟨yp,yo,ye⟩ := prop y (by simp)
  have ⟨rp,ro,re⟩ := prop r (by simp)
  have ⟨xp,xo,xe⟩ := prop x (by simp)
  have ⟨gp,go,ge⟩ := prop g (by simp)
  have ⟨kp,ko,ke⟩ := prop k (by simp)
  have ⟨mp,mo,me⟩ := prop m (by simp)
  have gaps := ord
  simp only [List.pairwise_cons,List.forall_mem_cons] at gaps
  have gap {x y : ℕ} (xo : Odd x) (yo : Odd y) (xy : x < y) : x+2 ≤ y := by
    obtain ⟨i,hi⟩ := xo
    obtain ⟨j,hj⟩ := yo
    omega
  have rl := gap yo ro (by omega)
  have xl := gap ro xo (by omega)
  have gl := gap xo go (by omega)
  have kl := gap go ko (by omega)
  have ml := gap ko mo (by omega)
  by_cases yl : 19 ≤ y
  · let xs : List (ℕ × ℕ) := [(3,12),(5,n.factorization 5)]
    let ys : List (ℕ × ℕ) := [(y,n.factorization y),(r,n.factorization r),(x,n.factorization x),(g,n.factorization g),(k,n.factorization k),(m,n.factorization m)]
    have start : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧
        s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3,12,true),(5,1,false)] xs := by
      exact .cons ⟨by decide,rfl,by decide,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,b5,by simp⟩ .nil)
    have ep : ((xs ++ ys).map fun (p,e) => p^e).prod = n := by
      simpa only [xs,ys,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one] using prod
    have later := assumptions.2 xs ys ⟨start,
      ⟨yl,by omega,yp,yo,ye,
       rl,by omega,rp,ro,re,
       xl,by omega,xp,xo,xe,
       gl,by omega,gp,go,ge,
       kl,by omega,kp,ko,ke,
       ml,by omega,mp,mo,me,trivial⟩,rfl⟩
    apply later
    · constructor
      · simp only [xs,ys,List.cons_append,List.nil_append,List.forall_mem_cons]
        exact ⟨by decide,by decide,yp,rp,xp,gp,kp,mp,by simp⟩
      · simpa [xs,ys,List.pairwise_cons] using ord
    · exact ep.symm ▸ size
    · exact ep.symm ▸ weird
    · exact ep.symm ▸ dd
  by_cases y13 : y = 13
  · subst y
    let xs : List (ℕ × ℕ) := [(3,12),(5,n.factorization 5),(13,n.factorization 13)]
    let ys : List (ℕ × ℕ) := [(r,n.factorization r),(x,n.factorization x),(g,n.factorization g),(k,n.factorization k),(m,n.factorization m)]
    have start : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧
        s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3,12,true),(5,1,false),(13,1,false)] xs := by
      exact .cons ⟨by decide,rfl,by decide,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,b5,by simp⟩ (.cons ⟨yp,rfl,ye,by simp⟩ .nil))
    have ep : ((xs ++ ys).map fun (p,e) => p^e).prod = n := by
      simpa only [xs,ys,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one] using prod
    have later := assumptions.1 xs ys ⟨start,
      ⟨rl,by omega,rp,ro,re,
       xl,by omega,xp,xo,xe,
       gl,by omega,gp,go,ge,
       kl,by omega,kp,ko,ke,
       ml,by omega,mp,mo,me,trivial⟩,rfl⟩
    apply later
    · constructor
      · simp only [xs,ys,List.cons_append,List.nil_append,List.forall_mem_cons]
        exact ⟨by decide,by decide,yp,rp,xp,gp,kp,mp,by simp⟩
      · simpa [xs,ys,List.pairwise_cons] using ord
    · exact ep.symm ▸ size
    · exact ep.symm ▸ weird
    · exact ep.symm ▸ dd
  have ny : y ≠ 7 := by
    intro hy
    subst y
    have dvd : 7^1 ∣ n := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization ha.pos.ne').mpr ye
    exact h7 (by simpa using dvd)
  have hy : y ∈ starters := by
    have t : ∀ w : Fin 19, 5 < w.val → w.val ≠ 7 → w.val ≠ 13 → w.val.Prime → w.val ∈ starters := by decide +kernel
    exact t ⟨y,lt_of_not_ge yl⟩ (show 5 < y by omega) ny y13 yp
  let a := n.factorization 5 - 1
  let b := n.factorization y - 1
  have eq : fixedN y a b * (r^(n.factorization r)*(x^(n.factorization x)*(g^(n.factorization g)*(k^(n.factorization k)*m^(n.factorization m))))) = n := by
    have pa : n.factorization 5 = a+1 := by unfold a;omega
    have pb : n.factorization y = b+1 := by unfold b;omega
    rw [pa,pb] at prod
    refine Eq.trans ?_ prod
    unfold fixedN B
    ring
  exact certify (a:=a) (h:=b) hy rp rl re xp xl xe gp gl ge kp kl ke mp ml me
    (by rw [eq];exact size) (by rw [eq];exact weird) checked

