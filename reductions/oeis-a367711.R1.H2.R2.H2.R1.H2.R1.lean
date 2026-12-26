import OMAReductions.R_oeis_a367711_R1_H2_R2_H2_R1

/-!
# Reduction oeis-a367711.R1.H2.R2.H2.R1.H2.R1: finite range vs tail

The target H2 says no composite value `a n ≤ n` occurs for `n ≥ 60`
(the listed exceptions all have `n < 60`). Equivalently (CompositeGt):
every composite value at index `n ≥ 60` exceeds `n`. This reduction
splits CompositeGt at `n = 4096`:

* H1 (finite range `60 ≤ n ≤ 4096`): attackable by kernel computation.
  The step checker below (`checkNext`, `next_eq_of_check`) already
  verifies the first 60 terms; extending the same checker is the
  intended route. Simulation (Python, 60,000 terms) confirms every
  composite term `a t > t` for `t ≥ 60`, with no exceptions in range.
* H2 (tail `n > 4096`): the dynamical core. Working form: every
  composite `m ≥ 60` occurs among the first `m - 1` terms. Counting
  at time `m - 1` reduces this to a dynamical bound: escapes
  `E(m) = #{t < m : a t > m}` versus unused primes
  `U(m) = #{p < m prime : p ∉ {a 1, ..., a (m-1)}}`; a minimal
  counterexample forces `E(m) = U(m) + 1`, so the tail is exactly
  `E(m) ≤ U(m)`. Proved infrastructure toward it is included below:
  the greedy step specification, the multiples lemma (a term chosen
  via a prime `q ∣ sopfr (a k)` forces all smaller multiples of `q`
  to be used already), the Margin invariant (seeded at `k = 9`,
  propagated), giving `sopfr (a n) < n` for `n ≥ 8` and `a n < n`
  for prime values. Dead ends already killed numerically (do not
  repeat): injections from escapes to unused primes via least prime
  factors of the escape, its cofactor, or its guide (138/879, 138/879,
  0/879 at `m = 10000`); single-prime hit counting
  (`#{c < m : q ∣ sopfr c} ≈ m·loglog m/(q·log m)`, far too small).
  Live route: in the window after all composites `< m` are placed,
  escapes appear isolated (max run 1 in simulation for `m ≥ 200`);
  the missing step is that `sopfr` of a window escape always has a
  prime factor that is an unused prime `< m` or divides `m`.
-/

-- Credit: @universe2explorer

namespace OMA.R_oeis_a367711_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a367711

/-! ## Proved infrastructure (kernel-checked; no hypotheses) -/

theorem mem_le_sum {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

theorem sum_le_prod {l : List ℕ} (h : ∀ q ∈ l, 2 ≤ q) : l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hy : 2 ≤ y := h y (by simp)
    have hys : ∀ q ∈ ys, 2 ≤ q := fun q hq => h q (List.mem_cons_of_mem y hq)
    have ih' := ih hys
    simp only [List.sum_cons, List.prod_cons]
    by_cases hempty : ys = []
    · simp [hempty]
    · have hprod2 : 2 ≤ ys.prod := by
        obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hempty
        have hz : 2 ≤ z := hys z (by simp)
        have h1 : 1 ≤ zs.prod := by
          have hprod_pos : ∀ l : List ℕ, (∀ q ∈ l, 2 ≤ q) → 1 ≤ l.prod := by
            intro l hl
            induction l with
            | nil => simp
            | cons w ws ihw =>
              simp only [List.prod_cons]
              have hw : 2 ≤ w := hl w (by simp)
              have hws : ∀ q ∈ ws, 2 ≤ q := fun q hq => hl q (List.mem_cons_of_mem w hq)
              have ihw' := ihw hws
              calc 1 ≤ w := by omega
                _ ≤ w * ws.prod := Nat.le_mul_of_pos_right w (by omega)
          exact hprod_pos zs (fun q hq => hys q (List.mem_cons_of_mem z hq))
        simp only [List.prod_cons]
        calc 2 ≤ z := hz
          _ ≤ z * zs.prod := Nat.le_mul_of_pos_right z (by omega)
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 2 := ⟨y - 2, by omega⟩
      obtain ⟨p', hp'⟩ : ∃ p', ys.prod = p' + 2 := ⟨ys.prod - 2, by omega⟩
      rw [hp']
      nlinarith [ih']

theorem sopfr_le {x : ℕ} (hx : x ≠ 0) : sopfr x ≤ x := by
  have hprod : (Nat.primeFactorsList x).prod = x := Nat.prod_primeFactorsList hx
  have hge : ∀ q ∈ Nat.primeFactorsList x, 2 ≤ q := by
    intro q hq
    have hp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    exact hp.two_le
  calc sopfr x = (Nat.primeFactorsList x).sum := rfl
    _ ≤ (Nat.primeFactorsList x).prod := sum_le_prod hge
    _ = x := hprod

theorem sopfr_ge_two {x : ℕ} (hx : 2 ≤ x) : 2 ≤ sopfr x := by
  unfold sopfr
  have hmem : x.minFac ∈ Nat.primeFactorsList x :=
    (Nat.mem_primeFactorsList_iff_dvd (by omega) (Nat.minFac_prime (by omega))).mpr
      (Nat.minFac_dvd x)
  have hp : x.minFac.Prime := Nat.minFac_prime (by omega)
  exact hp.two_le.trans (mem_le_sum hmem)

theorem sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  unfold sopfr
  rw [Nat.primeFactorsList_prime hp]
  simp

theorem sopfr_mul_prime {q k : ℕ} (hq : q.Prime) (hk : k ≠ 0) :
    sopfr (q * k) = q + sopfr k := by
  unfold sopfr
  have hperm : List.Perm (Nat.primeFactorsList (q * k)) (Nat.primeFactorsList q ++ Nat.primeFactorsList k) :=
    Nat.perm_primeFactorsList_mul hq.ne_zero hk
  rw [hperm.sum_eq, Nat.primeFactorsList_prime hq]
  simp

/-! ## The greedy step -/

theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih]

theorem a_succ (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  unfold a
  rw [if_neg (by omega : k + 1 ≠ 0)]
  have hlen : (terms (k + 1)).length = k + 2 := terms_length (k + 1)
  have hk : k < (terms (k + 1)).length := by omega
  simp only [Nat.add_sub_cancel]
  rw [List.getD_reverse k hk]
  have hidx : (terms (k + 1)).length - 1 - k = 1 := by omega
  rw [hidx]
  show (terms (k + 1)).getD 1 0 = (terms k).headD 0
  simp only [terms]
  rw [List.headD_eq_getD]
  rfl

theorem mem_terms_head (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  have hne : terms k ≠ [] := by
    intro h
    have := terms_length k
    simp [h] at this
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]
  simp

theorem value_mem (k : ℕ) : a (k + 1) ∈ terms k := by
  rw [a_succ]
  exact mem_terms_head k

/-- The eligible set at a step whose head is at least 2 is nonempty. -/
theorem choices_nonempty {l : List ℕ} (hl : 2 ≤ l.headD 0) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopfr (l.headD 0))}.Nonempty := by
  set F := sopfr (l.headD 0) with hF
  have hF2 : 2 ≤ F := sopfr_ge_two hl
  refine ⟨F * (l.sum + 1), Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
  · intro hmem
    have hle : F * (l.sum + 1) ≤ l.sum := mem_le_sum hmem
    have hge : l.sum + 1 ≤ F * (l.sum + 1) :=
      Nat.le_mul_of_pos_left (l.sum + 1) (by omega)
    omega
  · rw [Nat.gcd_eq_right (dvd_mul_right F (l.sum + 1))]
    omega

theorem next_spec {l : List ℕ} (hl : 2 ≤ l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (sopfr (l.headD 0)) := by
  unfold next
  exact Nat.sInf_mem (choices_nonempty hl)

theorem next_le {l : List ℕ} {m : ℕ}
    (hm : 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopfr (l.headD 0))) :
    next l ≤ m := by
  unfold next
  exact Nat.sInf_le hm

theorem head_large (k : ℕ) : 2 ≤ (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hspec := next_spec ih
    show 2 ≤ (terms (k + 1)).headD 0
    simp only [terms]
    simp only [List.headD_cons]
    obtain ⟨hpos, _, hgcd⟩ := hspec
    by_contra hlt
    have h1 : next (terms k) = 1 := by omega
    simp [h1] at hgcd

theorem value_ge_two (k : ℕ) : 2 ≤ a (k + 1) := by
  rw [a_succ]
  exact head_large k

theorem step_spec (k : ℕ) :
    0 < a (k + 2) ∧ a (k + 2) ∉ terms k ∧
      1 < Nat.gcd (a (k + 2)) (sopfr (a (k + 1))) := by
  have h := next_spec (head_large k)
  have hhead : (terms k).headD 0 = a (k + 1) := (a_succ k).symm
  have hnext : next (terms k) = a (k + 2) := by
    have := a_succ (k + 1)
    simp only [terms] at this
    simpa using this.symm
  rw [hhead, hnext] at h
  exact h

/-- Every multiple `j * q < a (k+2)` with `q ∣ sopfr (a (k+1))` was already used. -/
theorem multiples_used {k q j : ℕ} (hq : q.Prime)
    (hqdvd : q ∣ sopfr (a (k + 1))) (hj : 0 < j) (hlt : j * q < a (k + 2)) :
    j * q ∈ terms k := by
  by_contra hnot
  have hgcd : 1 < Nat.gcd (j * q) (sopfr (a (k + 1))) := by
    have hdvd : q ∣ Nat.gcd (j * q) (sopfr (a (k + 1))) :=
      Nat.dvd_gcd (dvd_mul_left q j) hqdvd
    have hpos : 0 < Nat.gcd (j * q) (sopfr (a (k + 1))) :=
      Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hj hq.pos)
    exact hq.one_lt.trans_le (Nat.le_of_dvd hpos hdvd)
  have hle : a (k + 2) ≤ j * q := by
    have hnext : next (terms k) = a (k + 2) := by
      have h := a_succ (k + 1)
      simp only [terms] at h
      simpa using h.symm
    rw [← hnext]
    apply next_le
    refine ⟨Nat.mul_pos hj hq.pos, hnot, ?_⟩
    rw [← a_succ]
    exact hgcd
  omega

/-! ## Finite prefix: the first 60 terms -/

private def checkNext (l : List ℕ) (v : ℕ) : Bool :=
  decide (0 < v) && !(l.contains v) &&
    decide (1 < Nat.gcd v (sopfr (l.headD 0))) &&
    (List.range v).all (fun m =>
      !(decide (0 < m) && !(l.contains m) &&
        decide (1 < Nat.gcd m (sopfr (l.headD 0)))))

theorem next_eq_of_check {l : List ℕ} {v : ℕ} (h : checkNext l v = true) :
    next l = v := by
  simp only [checkNext, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hvpos, hvnot⟩, hvgcd⟩, hall⟩ := h
  have hvnot' : v ∉ l := by
    intro hmem
    have h1 : l.contains v = true := List.contains_iff_mem.mpr hmem
    rw [h1] at hvnot
    simp at hvnot
  have hv : 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v (sopfr (l.headD 0)) :=
    ⟨hvpos, hvnot', hvgcd⟩
  unfold next
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra hlt
  push_neg at hlt
  have hmrange : m ∈ List.range v := List.mem_range.mpr hlt
  have hnot := List.all_eq_true.mp hall m hmrange
  obtain ⟨hmpos, hmnot, hmgcd⟩ := hm
  have hmcontains : l.contains m = false := by
    by_contra hc
    have h1 : l.contains m = true := Bool.not_eq_false _ |>.mp hc
    exact hmnot (List.contains_iff_mem.mp h1)
  have hnot2 : (decide (0 < m) && !l.contains m &&
      decide (1 < Nat.gcd m (sopfr (l.headD 0)))) = true := by
    rw [decide_eq_true_eq.mpr hmpos, hmcontains, decide_eq_true_eq.mpr hmgcd]
    rfl
  rw [hnot2] at hnot
  exact Bool.false_ne_true hnot

/-- The first sixty terms `a 1, …, a 60` (OEIS A367711). -/
private def vals : List ℕ :=
  [2, 4, 6, 5, 10, 7, 14, 3, 9, 8, 12, 21, 15, 16, 18, 20, 24, 27, 30, 22,
   13, 26, 25, 28, 11, 33, 32, 34, 19, 38, 35, 36, 40, 44, 39, 42, 45, 55,
   46, 50, 48, 66, 52, 17, 51, 54, 77, 56, 65, 57, 58, 31, 62, 60, 63, 78,
   64, 68, 49, 70]

theorem terms_eq (k : ℕ) (hk : k < 10) : terms k = (vals.take (k + 1)).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk59 : k < 9 := by omega
    have ih' := ih (by omega)
    have hcheck : checkNext ((vals.take (k + 1)).reverse) (vals[k + 1]'(by
        simp [vals]; omega)) = true := by
      interval_cases k <;> decide +kernel +revert
    have hnext : next (terms k) = vals[k + 1]'(by simp [vals]; omega) := by
      rw [ih']
      exact next_eq_of_check hcheck
    show terms (k + 1) = (vals.take (k + 1 + 1)).reverse
    simp only [terms]
    rw [hnext, ih']
    have hlen60 : vals.length = 60 := rfl
    have htake : vals.take (k + 2) = vals.take (k + 1) ++ [vals[k + 1]'(by
        simp [vals]; omega)] := by
      have hlt : k + 1 < vals.length := by rw [hlen60]; omega
      rw [show k + 2 = (k + 1) + 1 from rfl, List.take_succ, List.getElem?_eq_getElem hlt]
      simp
    rw [show k + 1 + 1 = k + 2 from rfl, htake, List.reverse_append]
    simp

theorem a_eq_of_lt {n : ℕ} (hn1 : 1 ≤ n) (hn60 : n ≤ 10) :
    a n = vals[n - 1]'(by simp [vals]; omega) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : k < 10 := by omega
  rw [a_succ, terms_eq k hk]
  have hhead : ((vals.take (k + 1)).reverse).headD 0 = vals[k]'(by simp [vals]; omega) := by
    have hlen60 : vals.length = 60 := rfl
    have hidx : min (k + 1) vals.length - 1 - 0 = k := by
      rw [hlen60, min_eq_left (by omega)]
      omega
    rw [List.headD_eq_getD,
      List.getD_reverse 0 (by rw [List.length_take, hlen60]; omega),
      List.length_take, hidx]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take]
    have hk60 : k < vals.length := by rw [hlen60]; omega
    simp [List.getElem?_eq_getElem hk60]
  exact hhead

/-! ## The Margin invariant -/

private def outside (p : ℕ) (s : Finset ℕ) : ℕ := (s.filter (fun z => ¬ p ∣ z)).card

private structure Margin (L x : ℕ) (s : Finset ℕ) : Prop where
  factors : ∀ p : ℕ, p.Prime → (∃ z ∈ s, p ∣ z) → p + L ≤ outside p s + 1
  total : sopfr x + L ≤ s.card + 1

theorem margin_extend {x y L : ℕ} {s : Finset ℕ} (hx : 2 ≤ x) (old : Margin L x s)
    (hypos : 0 < y) (hyfresh : y ∉ s) (hygcd : 1 < Nat.gcd y (sopfr x))
    (hymin : ∀ m, 0 < m → m ∉ s → 1 < Nat.gcd m (sopfr x) → y ≤ m) :
    Margin L y (insert y s) := by
  obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (show y.gcd (sopfr x) ≠ 1 by omega)
  have hqy : q ∣ y := hqdvd.trans (Nat.gcd_dvd_left y (sopfr x))
  have hqs : q ∣ sopfr x := hqdvd.trans (Nat.gcd_dvd_right y (sopfr x))
  obtain ⟨k, hyk⟩ := hqy
  have hqy : q ∣ y := ⟨k, hyk⟩
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    interval_cases k
    simp at hyk
    omega
  have carry (p : ℕ) (hp : p.Prime) (occurs : ∃ z ∈ s, p ∣ z) :
      p + L ≤ outside p (insert y s) + 1 := by
    have mono : outside p s ≤ outside p (insert y s) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    exact (old.factors p hp occurs).trans (by omega)
  have first (p : ℕ) (d : p ∣ y) (absent : ¬ ∃ z ∈ s, p ∣ z) :
      outside p (insert y s) = s.card := by
    unfold outside
    rw [Finset.filter_insert, if_neg (not_not_intro d)]
    congr 1
    exact Finset.filter_true_of_mem (fun z hz hit => absent ⟨z, hz, hit⟩)
  have qbound : q + L ≤ outside q (insert y s) + 1 := by
    by_cases occurs : ∃ z ∈ s, q ∣ z
    · exact carry q hqprime occurs
    · rw [first q hqy occurs]
      have := old.total
      have hqle : q ≤ sopfr x :=
        Nat.le_of_dvd (by have := sopfr_ge_two hx; omega) hqs
      omega
  have all_multiples : k ≤ ((insert y s).filter (fun z => q ∣ z)).card := by
    have images : ∀ i ∈ Finset.range k, q * (i + 1) ∈ ((insert y s).filter (fun z => q ∣ z)) := by
      intro i hi
      have hle : i + 1 ≤ k := Finset.mem_range.mp hi
      refine Finset.mem_filter.mpr ⟨?_, dvd_mul_right q (i + 1)⟩
      rcases hle.eq_or_lt with same | smaller
      · simp [same, ← hyk]
      · apply Finset.mem_insert_of_mem
        by_contra unused
        have hgcd : 1 < Nat.gcd (q * (i + 1)) (sopfr x) := by
          have hdvd : q ∣ Nat.gcd (q * (i + 1)) (sopfr x) :=
            Nat.dvd_gcd (dvd_mul_right q (i + 1)) hqs
          have hpos : 0 < Nat.gcd (q * (i + 1)) (sopfr x) :=
            Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hqprime.pos (Nat.succ_pos i))
          exact hqprime.one_lt.trans_le (Nat.le_of_dvd hpos hdvd)
        have hchosen := hymin _ (Nat.mul_pos hqprime.pos (Nat.succ_pos i)) unused hgcd
        rw [hyk] at hchosen
        simp only [Nat.succ_eq_add_one] at hchosen
        have : q * (i + 1) < q * k := Nat.mul_lt_mul_of_pos_left smaller hqprime.pos
        omega
    have inject : Set.InjOn (fun i : ℕ => q * (i + 1)) (↑(Finset.range k) : Set ℕ) := by
      intro u _ v _ same
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hqprime.pos same)
    simpa using Finset.card_le_card_of_injOn (fun i : ℕ => q * (i + 1)) images inject
  have partition := Finset.card_filter_add_card_filter_not (s := insert y s) (fun z => q ∣ z)
  change _ + outside q (insert y s) = _ at partition
  have size := Finset.card_insert_of_notMem hyfresh
  have combined : q + k + L ≤ (insert y s).card + 1 := by
    calc q + k + L = (q + L) + k := by omega
      _ ≤ (outside q (insert y s) + 1) + ((insert y s).filter (fun z => q ∣ z)).card :=
          Nat.add_le_add qbound all_multiples
      _ = (insert y s).card + 1 := by omega
  refine ⟨?_, ?_⟩
  · intro p hp occurs
    by_cases before : ∃ z ∈ s, p ∣ z
    · exact carry p hp before
    · obtain ⟨z, hz, hpz⟩ := occurs
      have hpy : p ∣ y := by
        rcases Finset.mem_insert.mp hz with rfl | hold
        · exact hpz
        · exact (before ⟨z, hold, hpz⟩).elim
      rw [first p hpy before]
      rw [hyk] at hpy
      rcases hp.dvd_mul.mp hpy with hpq | hpk
      · have hple : p ≤ q := Nat.le_of_dvd hqprime.pos hpq
        have hqle : q ≤ sopfr x :=
          Nat.le_of_dvd (by have := sopfr_ge_two hx; omega) hqs
        have := old.total
        omega
      · have hple : p ≤ k := Nat.le_of_dvd hkpos hpk
        have hp2 := hp.two_le
        have hq2 := hqprime.two_le
        omega
  · calc
      sopfr y + L = q + sopfr k + L := by
        rw [hyk, sopfr_mul_prime hqprime hkpos.ne']
      _ ≤ (insert y s).card + 1 := by
        have hkle : sopfr k ≤ k := sopfr_le hkpos.ne'
        omega

theorem margin_step {k L : ℕ}
    (h : Margin L ((terms k).headD 0) (terms k).toFinset) :
    Margin L ((terms (k + 1)).headD 0) (terms (k + 1)).toFinset := by
  have hspec := next_spec (head_large k)
  have hmin : ∀ m, 0 < m → m ∉ (terms k).toFinset →
      1 < Nat.gcd m (sopfr ((terms k).headD 0)) → next (terms k) ≤ m := by
    intro m hmpos hmnot hmgcd
    apply next_le
    refine ⟨hmpos, ?_, hmgcd⟩
    intro hmem
    exact hmnot (List.mem_toFinset.mpr hmem)
  have hext := margin_extend (head_large k) h hspec.1
    (by
      intro hmem
      exact hspec.2.1 (List.mem_toFinset.mp hmem))
    hspec.2.2 hmin
  have hterms : terms (k + 1) = next (terms k) :: terms k := rfl
  rw [hterms]
  simp only [List.headD_cons, List.toFinset_cons]
  exact hext

theorem margin_seed : Margin 2 ((terms 9).headD 0) (terms 9).toFinset := by
  rw [terms_eq 9 (by norm_num)]
  refine ⟨?_, ?_⟩
  · intro p hp hocc
    obtain ⟨z, hz, hpz⟩ := hocc
    have hzmem : z ∈ (vals.take 10).reverse := List.mem_toFinset.mp hz
    have hzle : z ≤ 14 := by
      have : z ∈ vals.take 10 := by
        have := List.mem_reverse.mp hzmem
        exact this
      simp [vals] at this
      omega
    have hzpos : 0 < z := by
      have : z ∈ vals.take 10 := List.mem_reverse.mp hzmem
      simp [vals] at this
      omega
    have hple : p ≤ 14 := le_trans (Nat.le_of_dvd hzpos hpz) hzle
    have hp2 := hp.two_le
    interval_cases p <;> simp [vals] at hz <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try norm_num [outside, vals] at hp) <;> (try norm_num at hpz) <;> (try decide)
  · decide +kernel

theorem margin_after (k : ℕ) (hk : 9 ≤ k) :
    Margin 2 ((terms k).headD 0) (terms k).toFinset := by
  induction k, hk using Nat.le_induction with
  | base => exact margin_seed
  | succ k _ ih => exact margin_step ih

theorem factor_sum_lt {n : ℕ} (hn : 8 ≤ n) : sopfr (a n) < n := by
  by_cases hlarge : 10 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := (margin_after k (by omega)).total
    have hcard : (terms k).toFinset.card ≤ k + 1 := by
      calc (terms k).toFinset.card ≤ (terms k).length := List.toFinset_card_le _
        _ = k + 1 := terms_length k
    rw [← a_succ] at h
    omega
  · interval_cases n <;> rw [a_eq_of_lt (by norm_num) (by norm_num)] <;> decide +kernel

theorem prime_term_lt {n : ℕ} (hn : 8 ≤ n) (hp : (a n).Prime) : a n < n := by
  have h := factor_sum_lt hn
  rw [sopfr_prime hp] at h
  exact h

/-! ## The two hypotheses -/

def H1 : Prop :=
  ∀ n : ℕ, 60 ≤ n → n ≤ 4096 → ¬ (a n).Prime → n < a n

def H2 : Prop :=
  ∀ n : ℕ, 4096 < n → ¬ (a n).Prime → n < a n

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2_H2_R1.H2 := by
  intro hfin htail n hn hnp hle
  by_cases h : n ≤ 4096
  · have hgt := hfin n hn h hnp
    omega
  · have hgt := htail n (by omega) hnp
    omega

end OMA.R_oeis_a367711_R1_H2_R2_H2_R1_H2_R1
