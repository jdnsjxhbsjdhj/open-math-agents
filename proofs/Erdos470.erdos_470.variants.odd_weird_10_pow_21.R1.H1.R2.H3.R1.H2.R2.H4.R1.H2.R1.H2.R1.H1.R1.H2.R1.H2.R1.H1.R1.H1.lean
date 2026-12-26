import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @para1lel
/-
# Three new primes after 3⁴·7·13²·19ᶜ

Lift the interval [19,6162] from 3⁴·7·13 through 13 and 19ᶜ. Size,
deficiency and geometric bounds secure the next two lifts. If the last
prime p satisfies 3p+19 > U for interval endpoint U and prefix A, size
forces exponent one. Since σ(A) is even, deficiency implies E ≤ 2A−2p.
Inserting p and 3p then suffices. Otherwise insert p,3p,7p,9p before
applying the residue argument.

For the small excesses E test σ(J) ∣ 2Jz+E at successive prefixes J.
In particular for J = 3⁴·7·13²·19²·41² and E = 18, the next prime must
exceed 1933. The three possible residual products are respectively
divisible by 7, 3 and 1933. In the last-prime test put d = 2J−σ(J).
When d > E, σ(J)−E ≤ dp ≤ 2J leaves only two possible primes.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddFourthPower19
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

private lemma cover_last {m p T : ℕ} (hm : 9 < m) (h3 : 3 ∣ m) (h7 : 7 ∣ m)
    (h9 : 9 ∣ m) (hp : 17 ≤ p) (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 19 T)
    (step : 3*p + 19 ≤ T) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 19 (T * p ^ e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 19+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 19 (T*p) := by
    apply cover_mul mp pp hres hcov
    intro x hx high
    have fresh (v : ℕ) : v*p ∉ m.properDivisors := fun h =>
      hnd (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
    have f1 := fresh 1
    have f3 := fresh 3
    have f7 := fresh 7
    have f9 := fresh 9
    have c1 := subsetSumIntervalInsert f1 hcov (by omega)
    have c3 := subsetSumIntervalInsert (v:=3*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c1 (by omega)
    have c7 := subsetSumIntervalInsert (v:=7*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c3 (by omega)
    have c9 := subsetSumIntervalInsert (v:=9*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c7 (by omega)
    have ins (v : ℕ) (dv : v ∣ m) (lt : v < m) : v*p ∈ (m*p).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp⟩
    obtain ⟨u,hu,hs⟩ := c9 x (by omega) (by omega)
    exact ⟨u, hu.trans (Finset.insert_subset (ins 9 h9 hm) (Finset.insert_subset (ins 7 h7 (by omega))
      (Finset.insert_subset (ins 3 h3 (by omega)) (Finset.insert_subset (ins 1 (one_dvd _) (by omega))
        (properDivisors_mono (dvd_mul_right m p) (Nat.mul_pos mp pp)))))), hs⟩
  cases e with
  | zero => simpa using hcov
  | succ e =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow (Nat.mul_pos mp pp) pp
      (residues_mono (dvd_mul_right m p) (Nat.mul_pos mp pp) hres) first
    have := Nat.mul_le_mul_right p (show 40 ≤ T by omega)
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
set_option maxHeartbeats 1200000 in
private lemma large_last {X p t E : ℕ}
    (xl : 4913 ≤ X) (pp : p.Prime) (pl : 17 ≤ p) (ht : 0 < t)
    (hnd : ¬ p ∣ (7371*X)) (hcov : Covered (7371*X).properDivisors 19 (6162*X))
    (size : 7371*X*p^t < 10^21) (even : 2 ∣ sigma 1 (7371*X))
    (defic : ∀ d ∈ (7371*X*p^t).properDivisors, d.Deficient)
    (balance : sigma 1 (7371*X)*sigma 1 (p^t) = 2*(7371*X*p^t)+E)
    (low : 19 ≤ E) (high : E ≤ 6162*X*p^t) :
    ∃ u ⊆ (7371*X*p^t).properDivisors, ∑ d ∈ u, d = E := by
  have d3 : 3 ∣ 7371*X := dvd_mul_of_dvd_left (by decide) _
  by_cases short : 3*p+19 ≤ 6162*X
  · exact cover_last (by omega) d3 (dvd_mul_of_dvd_left (by decide) _)
      (dvd_mul_of_dvd_left (by decide) _) pl hnd hcov short t E low high
  have one : t = 1 := by
    by_contra! h
    have bound := (Nat.pow_le_pow_left (by omega : 10000000 ≤ p) 2).trans
      (Nat.pow_le_pow_right pp.pos (by omega : 2 ≤ t))
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 7371 xl) bound).trans_lt size
    exact absurd this (by decide)
  subst t
  rw [pow_one] at balance ⊢
  rw [show sigma 1 p = p+1 by simpa [powerSum] using powerSum_eq_sigma pp 1] at balance
  have defA := defic (7371*X) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
    lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ pp.one_lt ht.ne')⟩)
  have defS : sigma 1 (7371*X) < 2*(7371*X) := by
    rw [sigma_one_apply]
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=7371*X)
    unfold Nat.Deficient at defA
    omega
  have gap := Nat.mul_le_mul_right p
    (show sigma 1 (7371*X)+2 ≤ 2*(7371*X) by omega)
  rw [add_mul, mul_assoc 2] at gap
  rw [mul_add,mul_one] at balance
  have pos : 0 < 7371*X*p := Nat.mul_pos (by omega) pp.pos
  have mono := properDivisors_mono (dvd_mul_right (7371*X) p) pos
  by_cases e0 : E ≤ 6162*X
  · obtain ⟨u,h,h'⟩ := hcov E low e0
    exact ⟨u,h.trans mono,h'⟩
  have fresh (v : ℕ) : v*p ∉ (7371*X).properDivisors := fun h =>
    hnd (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
  have ins (v : ℕ) (dv : v ∣ 7371*X) (lt : v < 7371*X) : v*p ∈ (7371*X*p).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp.pos⟩
  have c1 := subsetSumIntervalInsert (fresh 1) hcov (by omega)
  have m1 := Finset.insert_subset (ins 1 (one_dvd _) (by omega)) mono
  by_cases e1 : E ≤ 6162*X + 1*p
  · obtain ⟨u,h,h'⟩ := c1 E low (by omega)
    exact ⟨u,h.trans m1,h'⟩
  have c3 := subsetSumIntervalInsert (v:=3*p)
    (by simp only [Finset.mem_insert,not_or]; exact ⟨by omega,fresh 3⟩) c1 (by omega)
  obtain ⟨u,h,h'⟩ := c3 E low (by omega)
  exact ⟨u,h.trans (Finset.insert_subset (ins 3 d3 (by omega)) m1),h'⟩

private def lastTest (J S E : ℕ) : Bool :=
  let d := 2*J-S
  let u := 2*J/d
  decide (E < d) && [u-1,u].all fun p =>
    decide (10^21 ≤ J*p^11) && (List.range' 1 10).all fun t =>
      decide (S*powerSum p t ≠ 2*J*p^t+E)

set_option maxHeartbeats 1400000 in
private lemma last_ok {J S E p t : ℕ} (test : lastTest J S E = true)
    (pp : p.Prime) (ht : 0 < t) (ep : 0 < E)
    (sz : J*p^t < 10^21) (eq : S*sigma 1 (p^t) = 2*J*p^t+E) : False := by
  let d := 2*J-S
  let u := 2*J/d
  unfold lastTest at test
  dsimp only at test
  rw [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨gap,test⟩ := test
  have de : E < d := gap
  have dp : 0 < d := by omega
  have sdef : d+S = 2*J := Nat.sub_add_cancel (by omega)
  have ph := pp.one_lt
  have hi : p ≤ u := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    by_contra! h
    have small : S*p ≤ 2*J*(p-1) := by
      rw [Nat.mul_sub,Nat.mul_one]
      rw [mul_comm p,show d*p = 2*J*p-S*p by unfold d;rw [Nat.sub_mul]] at h
      omega
    have hh := bound_mul small (sigma_bound p t p pp pp.pos le_rfl)
    rw [eq,mul_comm (p-1)] at hh
    have pos : 0 < p*(p-1) := Nat.mul_pos pp.pos (by omega)
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh
  have lo : S ≤ d*p+E := by
    obtain ⟨x,rfl⟩ : ∃ x, t=x+1 := ⟨t-1,by omega⟩
    have h3 : p^(x+1) + p^x ≤ sigma 1 (p^(x+1)) := by
      rw [sigma_one_apply_prime_pow pp,Finset.sum_range_succ]
      rw [add_comm]
      exact Nat.add_le_add_right (Finset.single_le_sum (f:=fun i => p^i)
        (fun _ _ => Nat.zero_le _) (by simp)) _
    have h4 := Nat.mul_le_mul_left S h3
    rw [eq,mul_add,← sdef,add_mul,pow_succ] at h4
    have a := Nat.le_mul_of_pos_right E (pow_pos pp.pos x)
    by_contra! lt
    have h5 := Nat.mul_lt_mul_of_pos_right lt (pow_pos pp.pos x)
    rw [add_mul,mul_assoc d,mul_comm p] at h5
    omega
  have pl : u < p+2 := by
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    rw [mul_comm (p+2), mul_add]
    omega
  have mem : p ∈ [u-1,u] := by simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have ok := List.all_eq_true.mp test p mem
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  have tu : t < 11 := by
    by_contra! h
    exact (not_le_of_gt sz) (ok.1.trans (Nat.mul_le_mul_left J (Nat.pow_le_pow_right pp.pos h)))
  have tm : t ∈ List.range' 1 10 := List.mem_range'.mpr ⟨t-1,by omega,by omega⟩
  have bad := of_decide_eq_true (List.all_eq_true.mp ok.2 t tm)
  rw [powerSum_eq_sigma pp] at eq
  exact bad eq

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


private def pairCheck (J S E : ℕ) : Bool :=
  let w := multiplier J S E
  let a := w*(2*J)%S
  let b := w*E%S
  decide ((2*J+E)*1933 < S*1934 ∧ 0 < a ∧ 0 < b ∧ a*(10^21/J)+b < 4*S ∧
    ¬ Nat.Coprime ((S-b)/a) 40593 ∧ ¬ Nat.Coprime ((2*S-b)/a) 40593 ∧ ¬ Nat.Coprime ((3*S-b)/a) 40593)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
private lemma pairCheck_ok {J S E m p e t : ℕ} (ok : pairCheck J S E = true)
    (mp : m.Prime) (he : 0 < e) (pp : p.Prime) (pl : m+2 ≤ p)
    (pos : 0 < J) (bound : J*(m^e*p^t) < 10^21) (eq : S*(sigma 1 (m^e)*sigma 1 (p^t)) = 2*J*(m^e*p^t)+E) : False := by
  let w := multiplier J S E
  let a := w*(2*J)%S
  let b := w*E%S
  let z := m^e*p^t
  unfold pairCheck at ok
  dsimp only at ok
  obtain ⟨ll,ha,hb,hs,h1,h2,h3⟩ := of_decide_eq_true ok
  have ml : 1933 < m := by
    by_contra! le
    obtain ⟨x,rfl⟩ : ∃ x, e=x+1 := ⟨e-1,by omega⟩
    have h3 : m^(x+1) + m^x ≤ sigma 1 (m^(x+1)) := by
      rw [sigma_one_apply_prime_pow mp,Finset.sum_range_succ]
      rw [add_comm]
      exact Nat.add_le_add_right (Finset.single_le_sum (f:=fun i => m^i)
        (fun _ _ => Nat.zero_le _) (by simp)) _
    have h4 : p^t ≤ sigma 1 (p^t) := by
      rw [sigma_one_apply]
      have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=p^t)
      omega
    have lm := Nat.mul_le_mul_left (m^x) le
    have l5 : m^(x+1) * 1934 ≤ sigma 1 (m^(x+1)) * 1933 := by
      rw [pow_succ] at h3 ⊢
      omega
    have pos' := Nat.mul_pos (pow_pos mp.pos (x+1)) (pow_pos pp.pos t)
    have um := Nat.mul_lt_mul_of_pos_right ll pos'
    rw [mul_right_comm, mul_right_comm S,add_mul] at um
    have vl := Nat.mul_le_mul_left S (Nat.mul_le_mul l5 h4)
    rw [mul_right_comm, mul_right_comm (sigma 1 (m^(x+1))),←mul_assoc S _ 1934,←mul_assoc S _ 1933,eq] at vl
    have := Nat.le_mul_of_pos_right E pos'
    omega
  have cop (q : ℕ) (qp : q.Prime) (ql : 1933 < q) : q.Coprime 40593 := by
    have small (x : ℕ) (l : 0 < x) (u : x < q) : q.Coprime x :=
      qp.coprime_iff_not_dvd.mpr fun h => (not_lt_of_ge (Nat.le_of_dvd l h)) u
    exact ((small 3 (by decide) (by omega)).mul_right (small 7 (by decide) (by omega))).mul_right
      (small 1933 (by decide) (by omega))
  have cp : z.Coprime 40593 := ((cop m mp ml).pow_left e).mul_left
    ((cop p pp (by omega)).pow_left t)
  have hz : z ≤ 10^21 / J := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact bound.le)
  have reduced : (a*z+b) % S = 0 := by
    unfold a b z
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [mul_assoc, ← Nat.mul_add, ← eq, mul_left_comm, Nat.mul_mod_right]
  have high : a*z+b < 4*S := lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left a hz) b) hs
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero reduced
  have upper : u < 4 := by
    rw [hu,mul_comm S u] at high
    exact Nat.lt_of_mul_lt_mul_right high
  change 0 < b at hb
  have casesU : u = 1 ∨ u = 2 ∨ u = 3 := by
    have h : u ≠ 0 := fun e => by rw [e,mul_zero] at hu;omega
    omega
  rcases casesU with rfl|rfl|rfl
  · apply h1
    have key : S-b = a*z := by omega
    rw [key,Nat.mul_div_cancel_left _ ha]
    exact cp
  · apply h2
    have key : 2*S-b = a*z := by omega
    rw [key,Nat.mul_div_cancel_left _ ha]
    exact cp

  · apply h3
    have key : 3*S-b = a*z := by omega
    rw [key,Nat.mul_div_cancel_left _ ha]
    exact cp

private def candidates (limit : ℕ) : List ℕ :=
  (List.range' 17 (limit-17)).filter fun x => Nat.gcd x (Nat.factorial 16) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^11*p^d) && (List.range' 1 10).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private abbrev J (b : ℕ) : ℕ := 3^4*7^1*13^(b+1)
private abbrev S (b : ℕ) : ℕ := 968*powerSum 13 (b+1)

private def cap (d j a : ℕ) : ℕ := 2 + 2*d*j/(2*j-a)

private def sizeTest (b : ℕ) : Bool :=
  decide (S b * 64^4 ≤ 2*J b*63^4) &&
  scan (J b) (S b) 17 3 64 fun n s lo =>
    decide (s*256^3 ≤ 2*n*255^3) && scan n s lo 2 256 fun w a _ =>
      decide (10^21 ≤ w*500000^2 ∨ 2*w ≤ a ∨ a*500000^2 ≤ 2*w*499999^2)

private def branchTest (b E : ℕ) : Bool :=
  quick (J b) (S b) E ||
  (decide (S b * 64^4 ≤ 2*J b*63^4) &&
  scan (J b) (S b) 17 3 64 fun n s lo =>
    decide (lo ≠ 21) ||
    quick n s E || decide (2*n+E<s) ||
    (decide (s * cap 3 n s ^ 3 ≤ 2*n*(cap 3 n s - 1)^3) &&
      scan n s lo 2 (cap 3 n s) fun w a v =>
        quick w a E || decide (2*w+E < a) || pairCheck w a E ||
        (decide (a * cap 2 w a ^ 2 ≤ 2*w*(cap 2 w a - 1)^2) &&
          scan w a v 1 (cap 2 w a) fun z t _ =>
            quick z t E || decide (2*z+E<t) || lastTest z t E)))

private abbrev Verified : Prop := ∀ b ∈ ([1] : List ℕ), sizeTest b = true ∧ ∀ E ∈ [2,6,10,18], branchTest b E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 17 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 16) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-17, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 11 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 10 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)


private abbrev B : ℕ := 7371
private abbrev T : ℕ := 6162

private lemma covered_base : Covered B.properDivisors 19 T :=
  checkDivSet_sound (specs := [(3,4),(7,1),(13,1)])
    (prefLen := 8) (targetSum := 6181) (by decide +kernel)

private lemma res13 : Residues B 13 100 :=
  checkResidues_sound (ds := [1,3,7,9,21]) (by decide +kernel)

private lemma grow {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues B p A) (size : p*19 + A ≤ T+1)
    (cov : Covered (B*X).properDivisors 19 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 19 (T*(X*p^e)) := by
  have pos : 0 < B*X := Nat.mul_pos (by decide) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_right B X) pos res) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e

private lemma sigma_total {b g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 17 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 ((J b) * (g^c*(k^f*(m^e*p^t)))) = (S b) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) := by
  let l : List (ℕ × ℕ) := [(3,4),(7,1),(13,b+1),(g,c),(k,f),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,gp,kp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 7),
    powerSum_eq_sigma (by decide : Nat.Prime 13)] at eq
  have f : (J b) = 3^4*7^1*13^(b+1) := rfl
  have d : (S b) = powerSum 3 4 * powerSum 7 1 * powerSum 13 (b+1) := rfl
  rw [f,d]
  simpa only [mul_assoc] using eq

private lemma excess_upper {b g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 17 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    (S b) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) - 2*((J b) * (g^c*(k^f*(m^e*p^t)))) ≤ T * ((13^(b)) * (g^c*(k^f*(m^e*p^t)))) := by
  have b13 := sigma_bound 13 (b+1) 13 (by decide) (by decide) (by decide)
  rw [powerSum_eq_sigma (by decide : Nat.Prime 13)] at b13
  have br := bound_mul b13 (bound_mul (sigma_bound g c 17 gp (by omega) (by omega))
      (bound_mul (sigma_bound k f 17 kp (by omega) (by omega))
      (bound_mul (sigma_bound m e 17 mp (by omega) (by omega))
      (sigma_bound p t 17 pp (by omega) (by omega)))))
  unfold J S T
  rw [show 13^(b+1) = 13*13^(b) by ring] at br ⊢
  norm_num at br
  rw [mul_comm _ 786432, mul_comm _ 1085773] at br
  norm_num [mul_assoc] at br ⊢
  omega

private lemma base_le (b : ℕ) : 7371 ≤ J b := by
  unfold J; rw [pow_add]
  have : 1 ≤ 13^b := Nat.succ_le_of_lt (by positivity)
  omega

private lemma too_small4 {J S E v g k m p c f e t : ℕ} (vl : 1 < v)
    (gp : g.Prime) (gl : v ≤ g) (kp : k.Prime) (kl : v ≤ k) (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^4 ≤ 2 * J * (v - 1)^4) (ep : 0 < E)
    (eq : S * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2*J * (g^c*(k^f*(m^e*p^t))) + E) : False := by
  have hb := (bound_mul (sigma_bound g c v gp vl.le gl)
      (bound_mul (sigma_bound k f v kp vl.le kl)
      (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl))))
  have hb' : (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) * (v-1)^4 ≤ (g^c*(k^f*(m^e*p^t))) * v^4 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^4)] at hh
  have pos : 0 < v^4 * (v-1)^4 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh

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
  have hb := (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl))
  have hb' : (sigma 1 (m^e)*sigma 1 (p^t)) * (v-1)^2 ≤ (m^e*p^t) * v^2 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^2)] at hh
  have pos : 0 < v^2 * (v-1)^2 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh


private lemma too_large {A N E m e p t : ℕ} (bad : 2*N+E < A)
    (mp : m.Prime) (pp : p.Prime)
    (eq : A * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*N*(m^e*p^t)+E) : False := by
  have bigger (d : ℕ) : d ≤ sigma 1 d := by
    rw [sigma_one_apply]
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    omega
  have p0 : 0 < m^e*p^t := Nat.mul_pos (pow_pos mp.pos e) (pow_pos pp.pos t)
  have h := (Nat.mul_lt_mul_of_pos_right bad p0).trans_le
    (Nat.mul_le_mul_left A (Nat.mul_le_mul (bigger (m^e)) (bigger (p^t))))
  rw [add_mul,eq] at h
  exact (not_lt_of_ge (Nat.le_mul_of_pos_right E p0)) (Nat.lt_of_add_lt_add_left h)


private lemma too_large3 {A N E k f m e p t : ℕ} (bad : 2*N+E < A)
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime)
    (eq : A * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*N*(k^f*(m^e*p^t))+E) : False := by
  have bigger (d : ℕ) : d ≤ sigma 1 d := by
    rw [sigma_one_apply]
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    omega
  have p0 : 0 < k^f*(m^e*p^t) := Nat.mul_pos (pow_pos kp.pos f) (Nat.mul_pos (pow_pos mp.pos e) (pow_pos pp.pos t))
  have h := (Nat.mul_lt_mul_of_pos_right bad p0).trans_le
    (Nat.mul_le_mul_left A (Nat.mul_le_mul (bigger (k^f)) (Nat.mul_le_mul (bigger (m^e)) (bigger (p^t)))))
  rw [add_mul,eq] at h
  exact (not_lt_of_ge (Nat.le_mul_of_pos_right E p0)) (Nat.lt_of_add_lt_add_left h)


private lemma cap_gt (d n a : ℕ) : 1 < cap d n a := lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _)

set_option maxHeartbeats 1800000 in
private lemma prefix_bounds {b g k m p c f e t E : ℕ}
    (gp : g.Prime) (gl : 17 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : (J b) * (g^c*(k^f*(m^e*p^t))) < 10^21) (defic : ∀ d ∈ ((J b) * (g^c*(k^f*(m^e*p^t)))).properDivisors, d.Deficient)
    (test : sizeTest b = true) (ep : 0 < E)
    (eq : (S b) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2 * (J b) * (g^c*(k^f*(m^e*p^t))) + E) :
    g < 64 ∧ k < 256 ∧ m < 500000 := by
  have jp0 : 0 < J b := lt_of_lt_of_le (by decide) (base_le b)
  unfold sizeTest at test
  rw [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨geo0,a⟩ := test
  have g64 : g < 64 := by
    by_contra! hu
    exact too_small4 (v:=64) (by decide) gp hu kp (by omega) mp (by omega) pp
      (by omega) geo0 ep eq
  have s1 : (J b)*g^c * (k^f*(m^e*p^t)) < 10^21 := by simpa only [mul_assoc] using size
  have n1 : (J b)*g^c * g^3 < 10^21 := by
    have h := Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k))
        (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h' : g^3 ≤ k^f*(m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt s1
  have eq1 : (S b)*sigma 1 (g^c) * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) =
      2*((J b)*g^c) * (k^f*(m^e*p^t)) + E := by simpa only [mul_assoc] using eq
  have jp1 : 0 < (J b)*g^c := Nat.mul_pos jp0 (pow_pos gp.pos _)
  have a1 := scan_ok a gp gl gl g64 hc n1
  rw [Bool.and_eq_true,decide_eq_true_eq] at a1
  obtain ⟨geo1,t1⟩ := a1
  have ku : k < 256 := by
    by_contra! hu
    exact too_small3 (v:=256) (by decide) kp hu mp (by omega) pp (by omega) geo1 ep eq1
  have s2 : (J b)*g^c*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using size
  have n2 : (J b)*g^c*k^f * k^2 < 10^21 := by
    have h := Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    rw [sq]
    exact (Nat.mul_le_mul_left _ h).trans_lt s2
  have eq2 : (S b)*sigma 1 (g^c)*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) =
      2*((J b)*g^c*k^f) * (m^e*p^t) + E := by simpa only [mul_assoc] using eq
  have jp2 := Nat.mul_pos jp1 (pow_pos kp.pos f)
  have a2 := scan_ok t1 kp (by omega) kl ku hf n2
  refine ⟨g64,ku,?_⟩
  by_contra! high
  rcases of_decide_eq_true a2 with sz|ex|sm
  · have b1 := high.trans (Nat.le_self_pow he.ne' m)
    have b2 := (show 500000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
    rw [sq] at sz
    exact (not_le_of_gt s2) (sz.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul b1 b2)))
  · let A := J b*g^c*k^f
    have htail := (one_lt_pow₀ mp.one_lt he.ne').trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos pp.pos t))
    have smaller : A < A*(m^e*p^t) := lt_mul_of_one_lt_right jp2 htail
    have proper : A ∈ ((J b)*(g^c*(k^f*(m^e*p^t)))).properDivisors := by
      simpa only [A,mul_assoc] using Nat.mem_properDivisors.mpr ⟨dvd_mul_right A (m^e*p^t),smaller⟩
    have h := defic A proper
    have low : sigma 1 A < 2*A := by
      rw [sigma_one_apply]
      have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=A)
      unfold Nat.Deficient at h
      omega
    have eqA : sigma 1 A = S b * sigma 1 (g^c) * sigma 1 (k^f) := by
      simpa only [A,pow_zero,mul_one,show sigma 1 1 = 1 by simp,mul_assoc] using
        sigma_total (b:=b) (c:=c) (f:=f) (e:=0) (t:=0) gp gl kp kl mp ml pp pl
    rw [eqA] at low
    exact (not_le_of_gt low) ex
  · exact too_small2 (v:=500000) (by decide) mp high pp (by omega) sm ep eq2

private lemma not_in_base (b q : ℕ) (qp : q.Prime) (lq : 17 ≤ q) : q.Coprime (J b) := by
  have ok (p : ℕ) (a : 0 < p) (b : p < q) : q.Coprime p :=
    qp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt b (Nat.le_of_dvd a h))
  exact (((ok 3 (by decide) (by omega)).pow_right 4).mul_right
    ((ok 7 (by decide) (by omega)).pow_right 1)).mul_right ((ok 13 (by decide) (by omega)).pow_right (b+1))

set_option maxHeartbeats 1100000 in
private lemma coverage {b g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 17 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : (J b) * (g^c*(k^f*(m^e*p^t))) < 10^21)
    (defic : ∀ d ∈ ((J b) * (g^c*(k^f*(m^e*p^t)))).properDivisors, d.Deficient) :
    sizeTest b = true → ∀ E, 19 ≤ E → E ≤ T * ((13^(b)) * (g^c*(k^f*(m^e*p^t)))) →
      (S b) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2 * (J b) * (g^c*(k^f*(m^e*p^t))) + E →
      ∃ u ⊆ ((J b) * (g^c*(k^f*(m^e*p^t)))).properDivisors, ∑ d ∈ u, d = E := by
  have L0 : 17 ≤ g^c := gl.trans (Nat.le_self_pow hc.ne' g)
  have L1 : 17 ≤ k^f := (show 17 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L2 : 17 ≤ m^e := (show 17 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  intro test E low high balance
  obtain ⟨ub0,ub1,ub2⟩ := prefix_bounds gp gl hc kp kl hf mp ml he pp pl ht size defic test (by omega) balance
  have C0 : Covered (J b).properDivisors 19 (T*(13^(b))) := by
    have a := grow (X:=1) (by decide) (by decide) res13 (by decide)
      (by simpa using covered_base) (b)
    rw [show J b = B * (1*13^(b)) by unfold J B;ring]
    simpa only [one_mul] using a
  have P0 : 0 < (J b) := lt_of_lt_of_le (by decide) (base_le b)
  have V0 : 1 ≤ 13^b := Nat.succ_le_of_lt (by positivity)
  have D0 := (not_in_base b g gp (by omega))
  have dd : 567 ∣ J b := dvd_mul_right _ _
  have C1 := cover_last ((by decide : 9 < 7371).trans_le (base_le b))
    (dvd_trans (by decide : 3 ∣ 567) dd) (dvd_trans (by decide : 7 ∣ 567) dd)
    (dvd_trans (by decide : 9 ∣ 567) dd) gl
    (gp.coprime_iff_not_dvd.mp D0) C0 (by unfold T; omega) c
  have P1 := Nat.mul_pos P0 (pow_pos gp.pos c)
  have V1 := Nat.mul_le_mul V0 L0
  have D1 := ((not_in_base b k kp (by omega)).mul_right
      (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c))
  have C2 := cover_mul_fresh_pow P1 kp.pos (by decide : 1 ≤ 19)
    (kp.coprime_iff_not_dvd.mp D1) C1 (by unfold T; simp only [mul_assoc] at V1 ⊢;omega) f
  have P2 := Nat.mul_pos P1 (pow_pos kp.pos f)
  have V2 := Nat.mul_le_mul V1 L1
  have D2 := (((not_in_base b m mp (by omega)).mul_right
      (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f))
  have dd2 : 567 ∣ J b*g^c*k^f := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dd _) _
  have C3 := cover_last ((by decide : 9 < 567).trans_le (Nat.le_of_dvd P2 dd2))
    (dvd_trans (by decide : 3 ∣ 567) dd2) (dvd_trans (by decide : 7 ∣ 567) dd2)
    (dvd_trans (by decide : 9 ∣ 567) dd2) (by omega : 17 ≤ m)
    (mp.coprime_iff_not_dvd.mp D2) C2 (by unfold T; simp only [mul_assoc] at V2 ⊢;omega) e
  have P3 := Nat.mul_pos P2 (pow_pos mp.pos e)
  have D3 := ((((not_in_base b p pp (by omega)).mul_right
      (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right
      (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e))
  let X := 13^b*g^c*k^f*m^e
  have Xl : 4913 ≤ X := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul V0 L0) L1) L2
  have pack : (J b)*g^c*k^f*m^e = 7371*X := by unfold J X; ring
  have pack' : (J b)*(g^c*(k^f*(m^e*p^t))) = 7371*X*p^t := by
    rw [← pack];simp only [mul_assoc]
  have sA : sigma 1 (7371*X) = (S b) * (sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))) := by
    rw [← pack]
    simpa only [pow_zero,mul_one,show sigma 1 1 = 1 by simp,mul_assoc] using
      sigma_total (b:=b) (c:=c) (f:=f) (e:=e) (t:=0) gp gl kp kl mp ml pp pl
  rw [pack'] at size defic ⊢
  rw [pack] at D3 C3
  apply large_last Xl pp (by omega : 17 ≤ p) ht (pp.coprime_iff_not_dvd.mp D3)
    (by simpa only [T,X,mul_assoc] using C3) size _ defic _ low
  · simpa only [T,X,mul_assoc] using high
  · rw [sA]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 968) _) _
  · rw [sA,← pack']
    simpa only [mul_assoc] using balance

set_option maxHeartbeats 1800000 in
private lemma scan_excludes {b g k m p c f e t E : ℕ}
    (gp : g.Prime) (gl : 17 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : (J b) * (g^c*(k^f*(m^e*p^t))) < 10^21) (bm : b ∈ [1]) (skip : ¬ (g+2 ≠ 21)) (ok : Verified) (em : E ∈ [2,6,10,18]) (ep : 0 < E)
    (eq : (S b) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2 * (J b) * (g^c*(k^f*(m^e*p^t))) + E) : False := by
  have jp0 : 0 < J b := lt_of_lt_of_le (by decide) (base_le b)
  have h0 := (ok b bm).2 E em
  unfold branchTest at h0
  rw [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h0
  rcases h0 with quick0 | ⟨geo0,a⟩
  · exact quick_ok quick0 jp0 size eq
  have g64 : g < 64 := by
    by_contra! hu
    exact too_small4 (v:=64) (by decide) gp hu kp (by omega) mp (by omega) pp
      (by omega) geo0 ep eq
  have s1 : (J b)*g^c * (k^f*(m^e*p^t)) < 10^21 := by simpa only [mul_assoc] using size
  have n1 : (J b)*g^c * g^3 < 10^21 := by
    have h := Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k))
        (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h' : g^3 ≤ k^f*(m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt s1
  have eq1 : (S b)*sigma 1 (g^c) * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) =
      2*((J b)*g^c) * (k^f*(m^e*p^t)) + E := by simpa only [mul_assoc] using eq
  have jp1 : 0 < (J b)*g^c := Nat.mul_pos jp0 (pow_pos gp.pos _)
  have a1 := scan_ok a gp gl gl g64 hc n1
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a1
  rcases a1 with ((t1|t1)|t1)|⟨geo1,t1⟩
  · exact skip t1
  · exact quick_ok t1 jp1 s1 eq1
  · exact too_large3 t1 kp mp pp eq1
  have ku : k < cap 3 ((J b)*g^c) ((S b)*sigma 1 (g^c)) := by
    by_contra! hu
    exact too_small3 (cap_gt _ _ _) kp hu mp (by omega) pp (by omega) geo1 ep eq1
  have s2 : (J b)*g^c*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using size
  have n2 : (J b)*g^c*k^f * k^2 < 10^21 := by
    have h := Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    rw [sq]
    exact (Nat.mul_le_mul_left _ h).trans_lt s2
  have eq2 : (S b)*sigma 1 (g^c)*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) =
      2*((J b)*g^c*k^f) * (m^e*p^t) + E := by simpa only [mul_assoc] using eq
  have jp2 := Nat.mul_pos jp1 (pow_pos kp.pos f)
  have a2 := scan_ok t1 kp (by omega) kl ku hf n2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a2
  rcases a2 with ((t2|t2)|t2)|⟨geo2,t2⟩
  · exact quick_ok t2 jp2 s2 eq2
  · exact too_large t2 mp pp eq2
  · exact pairCheck_ok t2 mp he pp pl jp2 s2 eq2
  have mu : m < cap 2 ((J b)*g^c*k^f) ((S b)*sigma 1 (g^c)*sigma 1 (k^f)) := by
    by_contra! hu
    exact too_small2 (cap_gt _ _ _) mp hu pp (by omega) geo2 ep eq2
  have s3 : (J b)*g^c*k^f*m^e * p^t < 10^21 := by simpa only [mul_assoc] using size
  have n3 : (J b)*g^c*k^f*m^e * m^1 < 10^21 := by
    rw [pow_one]
    exact (Nat.mul_le_mul_left _ ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))).trans_lt s3
  have a3 := scan_ok t2 mp (by omega) ml mu he n3
  have eq3 : (S b)*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e) * sigma 1 (p^t) =
      2*((J b)*g^c*k^f*m^e) * p^t + E := by simpa only [mul_assoc] using eq
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a3
  rcases a3 with (a3|a3)|a3
  · exact quick_ok a3 (Nat.mul_pos jp2 (pow_pos mp.pos _)) s3 eq3
  · have h : p^t ≤ sigma 1 (p^t) := by
      rw [sigma_one_apply]
      have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := p^t)
      omega
    have v := (Nat.mul_lt_mul_of_pos_right a3 (pow_pos pp.pos t)).trans_le
      (Nat.mul_le_mul_left _ h)
    rw [add_mul,eq3] at v
    exact (Nat.not_le.mpr (Nat.lt_of_add_lt_add_left v)) (Nat.le_mul_of_pos_right E (pow_pos pp.pos t))
  · exact last_ok a3 pp ht ep s3 eq3

set_option maxHeartbeats 1100000 in
private lemma certify {b g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 17 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : (J b) * (g^c*(k^f*(m^e*p^t))) < 10^21)
    (hw : ((J b) * (g^c*(k^f*(m^e*p^t)))).Weird) (defic : ∀ d ∈ ((J b) * (g^c*(k^f*(m^e*p^t)))).properDivisors, d.Deficient)
    (bm : b ∈ [1]) (skip : ¬ (g+2 ≠ 21)) (ok : Verified) : False := by
  let n := (J b) * (g^c*(k^f*(m^e*p^t)))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = (S b) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) := sigma_total (b:=b) gp gl kp kl mp ml pp pl
  have cv := coverage (b:=b) gp gl hc kp kl hf mp ml he pp pl ht size defic (ok b bm).1
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ T * ((13^(b)) * (g^c*(k^f*(m^e*p^t)))) := by
    unfold E
    rw [eq]
    exact excess_upper (b:=b) gp gl kp kl mp ml pp pl
  by_cases L : 19 ≤ E
  · apply cv E L bound
    rw [← eq,mul_assoc 2]
    change sigma 1 n = 2*n+E
    unfold E;omega
  have d4 : 4 ∣ sigma 1 n := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 968) _) _
  have oddJ : Odd (J b) := (by decide : Odd (3^4*7^1 : ℕ)).mul ((by decide : Odd (13 : ℕ)).pow)
  have odd : Odd n := oddJ.mul (((gp.odd_of_ne_two (by omega)).pow).mul
    (((kp.odd_of_ne_two (by omega)).pow).mul
    (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow))))
  by_cases h14 : E = 14
  · have dn : 13 ∣ n := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : b+1 ≠ 0)) _) _
    have lt : 13 < n := (show 13 < J b by have := base_le b;omega).trans_le
      (Nat.le_mul_of_pos_right _ (by have := gp.pos; have := kp.pos; have := mp.pos;have := pp.pos;positivity))
    have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩
    have h13 : 13 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dn,lt⟩
    change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,13},Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h13),?_⟩
    rw [h14];decide
  have em : E ∈ [2,6,10,18] := by
    obtain ⟨w,hw⟩ := odd
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold E
    omega
  exfalso
  apply scan_excludes gp gl hc kp kl hf mp ml he pp pl ht size bm skip ok em (by unfold E;omega)
  rw [← eq, mul_assoc 2]
  change sigma 1 n = 2*n+E
  unfold E;omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddFourthPower19

open OddFourthPower19

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  intro closes xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(k,f),(m,e),(p,t)] =>
    obtain ⟨kl,_,kp,_,hf,ml,_,mp,_,he,pl,_,pp,_,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h7 hs =>
    cases hs with | cons h13 hs =>
    cases hs with | cons h19 hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    cases fixed _ h7.2.1 h7.2.2.2
    cases fixed _ h13.2.1 h13.2.2.2
    obtain ⟨c,hc⟩ : ∃ c, 0 < c ∧ _ = (19,c) := ⟨_,h19.2.2.1,Prod.ext h19.2.1.symm rfl⟩
    obtain ⟨hc,rfl⟩ := hc
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^4*(7^1*(13^2*(19^c*(k^f*(m^e*p^t))))) = J 1 * (19^c*(k^f*(m^e*p^t))) := by
      simp only [J, mul_assoc]
    rw [pack]
    intro size weird defic
    exact certify (b:=1) (g:=19) (by decide) (by decide) hc kp kl hf mp ml he pp pl ht
      size weird defic (by decide) (by decide) checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ => simp at hl
