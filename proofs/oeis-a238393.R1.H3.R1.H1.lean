import OMAReductions.R_oeis_a238393_R1_H3_R1

-- The partition computation is adapted from @prathameshnium's merged
-- proofs/OeisA41.noPowerPartitionNumber.R1.H1.R1.H1.lean.
-- Use the partition digits for both factors of each witness.
namespace PartitionPrimes
open OMA.S_oeis_a238393

open PowerSeries PowerSeries.WithPiTopology

/-- `(-1)^j`. -/
def sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

/-- The pentagonal number of `j`. -/
def pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

/-- The pentagonal number of `-j`. -/
def pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

/-- The terms of index `j` and `-j` of the pentagonal series truncated at degree `N`, at `b`. -/
def term (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

/-- `term N b j`, divided by `b ^ pP j`. -/
def leaf (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then 1 else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

/-- A pair `(v, o)` with `v * b ^ o` the sum of `term N b j` for `lo ≤ j < lo + len`.
The balanced split keeps every intermediate number small. -/
def node (N b : ℕ) : ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, lo, len => (∑ i ∈ Finset.range len, term N b (lo + i), 0)
  | d + 1, lo, len =>
    if len = 0 then (0, 0) else
    if len = 1 then (leaf N b lo, pP lo) else
    let l := node N b d lo (len / 2)
    let r := node N b d (lo + len / 2) (len - len / 2)
    let o := min l.2 r.2
    (l.1 * ((b ^ (l.2 - o) : ℕ) : ℤ) + r.1 * ((b ^ (r.2 - o) : ℕ) : ℤ), o)

/-! ## Correctness of the tree -/

lemma pP_le_pN (j : ℕ) : pP j ≤ pN j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pP, pN]
  · exact (pentagonal_lt_pentagonal_neg (by exact_mod_cast hj)).le

lemma leaf_spec (N b j : ℕ) : leaf N b j * ((b ^ pP j : ℕ) : ℤ) = term N b j := by
  have h := pP_le_pN j
  have hp : (b ^ pN j : ℕ) = b ^ (pN j - pP j) * b ^ pP j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold leaf term
  rw [hp]
  push_cast
  split_ifs <;> ring

lemma node_spec (N b : ℕ) (d : ℕ) : ∀ lo len : ℕ,
    (node N b d lo len).1 * ((b ^ (node N b d lo len).2 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range len, term N b (lo + i) := by
  induction d with
  | zero => intro lo len; simp [node]
  | succ d ih =>
    intro lo len
    rw [node]
    split_ifs with h0 h1
    · simp [h0]
    · subst h1
      simpa using leaf_spec N b lo
    · dsimp only
      have hl := ih lo (len / 2)
      have hr := ih (lo + len / 2) (len - len / 2)
      set l := node N b d lo (len / 2)
      set r := node N b d (lo + len / 2) (len - len / 2)
      have hsplit : len = len / 2 + (len - len / 2) := by omega
      have hsum : ∑ i ∈ Finset.range len, term N b (lo + i) =
          ∑ i ∈ Finset.range (len / 2), term N b (lo + i) +
            ∑ i ∈ Finset.range (len - len / 2), term N b (lo + len / 2 + i) := by
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        simp only [add_assoc]
      rw [hsum]
      have e1 : ((b ^ (l.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ l.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
      have e2 : ((b ^ (r.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ r.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
      rw [← hl, ← hr]
      linear_combination l.1 * e1 + r.1 * e2

/-! ## The pentagonal series, truncated and evaluated -/

lemma neg_one_pow_eq_sgn (j : ℕ) : (-1 : ℤ) ^ j = sgn j := by
  unfold sgn
  split_ifs with h
  · exact Even.neg_one_pow (Nat.even_iff.2 h)
  · exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))

lemma negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
  unfold sgn
  split_ifs with h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

lemma coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
  rw [pP, coeff_pentagonalSeries_pentagonal]
  simp [neg_one_pow_eq_sgn, negOnePow_natCast]

lemma coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
  rw [pN, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
  simp [neg_one_pow_eq_sgn, negOnePow_natCast]

lemma abs_coeff_le_one (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hi
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  · rw [coeff_pentagonalSeries_eq_zero _ hi]; simp

lemma pP_inj : Function.Injective pP := fun a c h => by
  have := pentagonal_injective h
  exact_mod_cast this

lemma pN_inj : Function.Injective pN := fun a c h => by
  have := pentagonal_injective h
  have : (a : ℤ) = c := by linarith
  exact_mod_cast this

/-- The truncated pentagonal series at `b`, as a sparse sum. -/
lemma sum_reindex (N J b : ℕ) (hJ1 : N < pentagonal ((J : ℤ) + 1))
    (hJ2 : N < pentagonal (-((J : ℤ) + 1))) :
    ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (b : ℤ) ^ i =
      ∑ j ∈ Finset.range (J + 1), term N b j := by
  set P := pentagonalSeries ℤ
  set A := ((Finset.range (J + 1)).filter (fun j => pP j ≤ N)).image pP
  set B := ((Finset.range (J + 1)).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
  have hA : ∑ j ∈ Finset.range (J + 1), (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) =
      ∑ i ∈ A, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pP]
  have hB : ∑ j ∈ Finset.range (J + 1),
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) =
      ∑ i ∈ B, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pN]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
    have hc0 := (Finset.mem_filter.1 hc).2.1
    have h := pentagonal_injective hac
    omega
  have hterm : ∀ j, term N b j = (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) := by
    intro j; unfold term; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
  · intro i hi hni
    have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
    by_contra hne
    have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
    have hr : i ∈ Set.range pentagonal := by
      by_contra h
      exact hc (coeff_pentagonalSeries_eq_zero _ h)
    obtain ⟨k, rfl⟩ := hr
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have hjJ : j ≤ J := by
        by_contra hjJ
        have := pentagonal_strictMonoOn.monotoneOn (a := (J : ℤ) + 1) (b := (j : ℤ))
          (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
        omega
      apply hni
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcJ : c ≤ J := by
        by_contra hcJ
        have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := -((J : ℤ) + 1))
          (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
        omega
      apply hni
      apply Finset.mem_union_right
      exact Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

/-! ## Reading coefficients off as digits -/

lemma digits_aux (b : ℤ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℤ), (∀ i < L, 0 ≤ d i ∧ d i < b) →
    0 ≤ ∑ i ∈ Finset.range L, d i * b ^ i ∧ ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h0, h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    obtain ⟨hd0, hd1⟩ := hd 0 (by omega)
    rw [hsum]
    refine ⟨by positivity, ?_, ?_⟩
    · have : S ≤ b ^ L - 1 := by omega
      calc d 0 + b * S ≤ (b - 1) + b * (b ^ L - 1) := by nlinarith
        _ = b ^ (L + 1) - 1 := by ring
        _ < b ^ (L + 1) := by omega
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hd0 hd1
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
        rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
        exact h2 m (by omega)

/-! ## The generating function -/

lemma partitionNumber_eq_card (n : ℕ) :
    (p n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [p, Nat.Partition.restricted]

lemma gf : PowerSeries.mk (fun n => (p n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (p n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

/-- A crude bound: a partition is determined by its part counts. -/
lemma pn_le (n : ℕ) : p n ≤ 2 ^ (n + n - 1) := by
  have h1 : p n = (Finset.univ : Finset n.Partition).card := by
    simp [p]
  have h2 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset n.Partition))
    (t := (Finset.Icc 1 n).finsuppAntidiag n) Nat.Partition.toFinsuppAntidiag
    (fun p _ => Nat.Partition.toFinsuppAntidiag_mem_finsuppAntidiag p)
    ((Nat.Partition.toFinsuppAntidiag_injective n).injOn)
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Nat.card_Icc, Nat.add_sub_cancel] at h2
  rw [h1]
  exact h2.trans (Nat.choose_le_two_pow _ _)

lemma eval_trunc_gen (f : PowerSeries ℤ) (N : ℕ) (x : ℤ) :
    (trunc (N + 1) f).eval x = ∑ i ∈ Finset.range (N + 1), coeff i f * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-- The truncated generating function times the truncated pentagonal series is `1` modulo
`b ^ (N + 1)`, after substituting `X = b`. -/
lemma kronecker_inverse (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), (p i : ℤ) * b ^ i) *
      (∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * b ^ i) - 1 := by
  set PG := PowerSeries.mk (fun n => (p n : ℤ)) with hPG
  have hcoef : ∀ d < N + 1,
      (trunc (N + 1) PG * trunc (N + 1) (pentagonalSeries ℤ) - 1).coeff d = 0 := by
    intro d hd
    have h := trunc_trunc_mul_trunc (n := N + 1) PG (pentagonalSeries ℤ)
    rw [gf, trunc_one] at h
    have h' := congrArg (fun q : Polynomial ℤ => q.coeff d) h
    simp only [coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h'
    rw [Polynomial.coeff_sub, h', sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hcoef)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, eval_trunc_gen] at hdvd
  simpa [hPG] using hdvd

/-! ## The computation -/

/-- Newton iteration for an inverse modulo `b ^ m`, doubling `m` up to `N + 1`. -/
def newt (e : ℤ) (b N : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, y => y
  | s + 1, m, y =>
    let m' := min (2 * m) (N + 1)
    let M : ℤ := ((b ^ m' : ℕ) : ℤ)
    newt e b N s m' (y * (2 - e % M * y) % M)

/-- The degree. -/
def N0 : ℕ := 366

/-- The number of pentagonal index pairs below the degree. -/
def J0 : ℕ := 15

/-- The base of the substitution. -/
def bb : ℕ := 2 ^ 732

/-- `E(bb)`, the truncated pentagonal series at `bb`. -/
def Ev : ℤ := (node N0 bb 20 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 20 0 (J0 + 1)).2 : ℕ) : ℤ)

/-- The modulus `bb ^ (N0 + 1)`. -/
def BB : ℤ := ((bb ^ (N0 + 1) : ℕ) : ℤ)

/-- The inverse of `E(bb)` modulo `BB`. -/
def xinv : ℤ := newt Ev bb N0 9 1 1

/-- Everything the kernel checks. -/
def cert : Bool :=
  decide (0 ≤ xinv) && decide (xinv < BB) && decide (Ev * xinv % BB = 1)
theorem cert_true : cert = true := by
  decide +kernel
lemma bb_pos : 1 < bb := Nat.one_lt_two_pow (by norm_num)

lemma Ev_eq : Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (bb : ℤ) ^ i := by
  have h := node_spec N0 bb 20 0 (J0 + 1)
  simp only [zero_add] at h
  unfold Ev
  rw [sum_reindex N0 J0 bb (by decide) (by decide)]
  exact h

theorem digit (k : ℕ) (hk : k ≤ 366) :
    p k = xinv.toNat / bb ^ k % bb := by
  have hc := cert_true
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hc
  set xn := xinv.toNat with hxn
  have hx : (xn : ℤ) = xinv := Int.toNat_of_nonneg h0
  have hb : (0 : ℤ) < bb := by exact_mod_cast (show 0 < bb by have := bb_pos; omega)
  have hBB : BB = (bb : ℤ) ^ (N0 + 1) := by rw [BB, Nat.cast_pow]
  have hB1 : (1 : ℤ) < BB := by
    rw [BB]
    exact_mod_cast Nat.one_lt_pow (by norm_num [N0]) bb_pos
  -- the digits of `P(bb)` are the partition numbers
  have hd : ∀ i < N0 + 1,
      0 ≤ (p i : ℤ) ∧ (p i : ℤ) < bb := by
    intro i hi
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hlt : 2 ^ (i + i - 1) < bb := by
      unfold bb
      exact Nat.pow_lt_pow_right (by norm_num) (by simp only [N0] at hi; omega)
    exact_mod_cast (pn_le i).trans_lt hlt
  obtain ⟨g0, g1, g2⟩ :=
    digits_aux (bb : ℤ) hb (N0 + 1) (fun i => (p i : ℤ)) hd
  set Pb := ∑ i ∈ Finset.range (N0 + 1), (p i : ℤ) * (bb : ℤ) ^ i with hPb
  -- `P(bb) * E(bb) ≡ 1` and `E(bb) * xinv ≡ 1`, so `P(bb) ≡ xinv`
  have e1 : Pb * Ev ≡ 1 [ZMOD BB] := by
    rw [hBB, Ev_eq]
    exact (Int.modEq_iff_dvd.mpr (kronecker_inverse N0 bb)).symm
  have e2 : Ev * xinv ≡ 1 [ZMOD BB] := by
    unfold Int.ModEq
    rw [h2, Int.emod_eq_of_lt (by norm_num) hB1]
  have e3 : Pb ≡ xinv [ZMOD BB] := by
    calc Pb = Pb * 1 := (mul_one _).symm
      _ ≡ Pb * (Ev * xinv) [ZMOD BB] := (e2.mul_left Pb).symm
      _ = (Pb * Ev) * xinv := by ring
      _ ≡ 1 * xinv [ZMOD BB] := e1.mul_right xinv
      _ = xinv := one_mul _
  have hPx : Pb = xinv := by
    have h := e3
    unfold Int.ModEq at h
    rwa [Int.emod_eq_of_lt g0 (hBB ▸ g1), Int.emod_eq_of_lt h0 h1] at h
  -- read off digit `k`
  have hk' : k < N0 + 1 := by simp only [N0]; omega
  have hdig := g2 k hk'
  rw [hPx, ← hx] at hdig
  have hnat : p k = xn / bb ^ k % bb := by
    have : ((xn / bb ^ k % bb : ℕ) : ℤ) = (p k : ℤ) := by
      push_cast
      exact hdig
    exact_mod_cast this.symm
  exact hnat

-- Binary powering and Lucas criterion from the merged A155860 reduction
-- oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.
private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    have : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this


private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 5000) && (List.range' 2 69).all (fun d => decide (p ≤ d ∨ p % d ≠ 0))

private theorem trial_prime {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hhi⟩, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hmin := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hb : p.minFac < 71 := by nlinarith
  have hm : p.minFac < p := by nlinarith
  have hd := List.all_eq_true.mp hall p.minFac (by rw [List.mem_range'_1]; omega)
  exact (of_decide_eq_true hd).resolve_left (not_le.mpr hm) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))


private theorem consP {x : ℕ} {xs : List ℕ} (hx : x.Prime) (hs : ∀ q ∈ xs, Nat.Prime q) :
    ∀ q ∈ x :: xs, Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact hx
  · exact hs q h

private theorem nilP : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem h3 : Nat.Prime 3 := trial_prime (by decide +kernel)
private theorem h5 : Nat.Prime 5 := trial_prime (by decide +kernel)
private theorem h19 : Nat.Prime 19 := trial_prime (by decide +kernel)
private theorem h13 : Nat.Prime 13 := trial_prime (by decide +kernel)
private theorem h43 : Nat.Prime 43 := trial_prime (by decide +kernel)
private theorem h29 : Nat.Prime 29 := trial_prime (by decide +kernel)
private theorem h59 : Nat.Prime 59 := trial_prime (by decide +kernel)
private theorem h83 : Nat.Prime 83 := trial_prime (by decide +kernel)
private theorem h223 : Nat.Prime 223 := trial_prime (by decide +kernel)
private theorem h307 : Nat.Prime 307 := trial_prime (by decide +kernel)
private theorem h1009 : Nat.Prime 1009 := trial_prime (by decide +kernel)
private theorem h269 : Nat.Prime 269 := trial_prime (by decide +kernel)
private theorem h1759 : Nat.Prime 1759 := trial_prime (by decide +kernel)
private theorem h461 : Nat.Prime 461 := trial_prime (by decide +kernel)
private theorem h593 : Nat.Prime 593 := trial_prime (by decide +kernel)
private theorem h769 : Nat.Prime 769 := trial_prime (by decide +kernel)
private theorem h2939 : Nat.Prime 2939 := trial_prime (by decide +kernel)
private theorem h3761 : Nat.Prime 3761 := trial_prime (by decide +kernel)
private theorem h1583 : Nat.Prime 1583 := trial_prime (by decide +kernel)
private theorem h2003 : Nat.Prime 2003 := trial_prime (by decide +kernel)
private theorem h2 : Nat.Prime 2 := trial_prime (by decide +kernel)
private theorem h941 : Nat.Prime 941 := trial_prime (by decide +kernel)
private theorem h7529 : Nat.Prime 7529 :=
  lucas_prime _ 3 [2,2,2,941] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h941 (nilP))))) (by decide +kernel)

private theorem h47 : Nat.Prime 47 := trial_prime (by decide +kernel)
private theorem h67 : Nat.Prime 67 := trial_prime (by decide +kernel)
private theorem h6299 : Nat.Prime 6299 :=
  lucas_prime _ 2 [2,47,67] (by decide) (by decide)
    (consP h2 (consP h47 (consP h67 (nilP)))) (by decide +kernel)

private theorem h2741 : Nat.Prime 2741 := trial_prime (by decide +kernel)
private theorem h16447 : Nat.Prime 16447 :=
  lucas_prime _ 3 [2,3,2741] (by decide) (by decide)
    (consP h2 (consP h3 (consP h2741 (nilP)))) (by decide +kernel)

private theorem h164471 : Nat.Prime 164471 :=
  lucas_prime _ 13 [2,5,16447] (by decide) (by decide)
    (consP h2 (consP h5 (consP h16447 (nilP)))) (by decide +kernel)

private theorem h4871 : Nat.Prime 4871 := trial_prime (by decide +kernel)
private theorem h37 : Nat.Prime 37 := trial_prime (by decide +kernel)
private theorem h61 : Nat.Prime 61 := trial_prime (by decide +kernel)
private theorem h9029 : Nat.Prime 9029 :=
  lucas_prime _ 2 [2,2,37,61] (by decide) (by decide)
    (consP h2 (consP h2 (consP h37 (consP h61 (nilP))))) (by decide +kernel)

private theorem h18059 : Nat.Prime 18059 :=
  lucas_prime _ 2 [2,9029] (by decide) (by decide)
    (consP h2 (consP h9029 (nilP))) (by decide +kernel)

private theorem h587 : Nat.Prime 587 := trial_prime (by decide +kernel)
private theorem h22307 : Nat.Prime 22307 :=
  lucas_prime _ 2 [2,19,587] (by decide) (by decide)
    (consP h2 (consP h19 (consP h587 (nilP)))) (by decide +kernel)

private theorem h7 : Nat.Prime 7 := trial_prime (by decide +kernel)
private theorem h73 : Nat.Prime 73 := trial_prime (by decide +kernel)
private theorem h136949 : Nat.Prime 136949 :=
  lucas_prime _ 3 [2,2,7,67,73] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7 (consP h67 (consP h73 (nilP)))))) (by decide +kernel)

private theorem h41 : Nat.Prime 41 := trial_prime (by decide +kernel)
private theorem h16811 : Nat.Prime 16811 :=
  lucas_prime _ 7 [2,5,41,41] (by decide) (by decide)
    (consP h2 (consP h5 (consP h41 (consP h41 (nilP))))) (by decide +kernel)

private theorem h33623 : Nat.Prime 33623 :=
  lucas_prime _ 5 [2,16811] (by decide) (by decide)
    (consP h2 (consP h16811 (nilP))) (by decide +kernel)

private theorem h4561 : Nat.Prime 4561 := trial_prime (by decide +kernel)
private theorem h27367 : Nat.Prime 27367 :=
  lucas_prime _ 3 [2,3,4561] (by decide) (by decide)
    (consP h2 (consP h3 (consP h4561 (nilP)))) (by decide +kernel)

private theorem h1789 : Nat.Prime 1789 := trial_prime (by decide +kernel)
private theorem h50093 : Nat.Prime 50093 :=
  lucas_prime _ 2 [2,2,7,1789] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7 (consP h1789 (nilP))))) (by decide +kernel)

private theorem h2113 : Nat.Prime 2113 := trial_prime (by decide +kernel)
private theorem h25357 : Nat.Prime 25357 :=
  lucas_prime _ 2 [2,2,3,2113] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h2113 (nilP))))) (by decide +kernel)

private theorem h101429 : Nat.Prime 101429 :=
  lucas_prime _ 2 [2,2,25357] (by decide) (by decide)
    (consP h2 (consP h2 (consP h25357 (nilP)))) (by decide +kernel)

private theorem h577 : Nat.Prime 577 := trial_prime (by decide +kernel)
private theorem h36929 : Nat.Prime 36929 :=
  lucas_prime _ 3 [2,2,2,2,2,2,577] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h577 (nilP)))))))) (by decide +kernel)

private theorem h73859 : Nat.Prime 73859 :=
  lucas_prime _ 2 [2,36929] (by decide) (by decide)
    (consP h2 (consP h36929 (nilP))) (by decide +kernel)

private theorem h1283 : Nat.Prime 1283 := trial_prime (by decide +kernel)
private theorem h148829 : Nat.Prime 148829 :=
  lucas_prime _ 2 [2,2,29,1283] (by decide) (by decide)
    (consP h2 (consP h2 (consP h29 (consP h1283 (nilP))))) (by decide +kernel)

private theorem h233 : Nat.Prime 233 := trial_prime (by decide +kernel)
private theorem h6991 : Nat.Prime 6991 :=
  lucas_prime _ 6 [2,3,5,233] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h233 (nilP))))) (by decide +kernel)

private theorem h251677 : Nat.Prime 251677 :=
  lucas_prime _ 2 [2,2,3,3,6991] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h6991 (nilP)))))) (by decide +kernel)

private theorem h23 : Nat.Prime 23 := trial_prime (by decide +kernel)
private theorem h439 : Nat.Prime 439 := trial_prime (by decide +kernel)
private theorem h39511 : Nat.Prime 39511 :=
  lucas_prime _ 3 [2,3,3,5,439] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h5 (consP h439 (nilP)))))) (by decide +kernel)

private theorem h1817507 : Nat.Prime 1817507 :=
  lucas_prime _ 2 [2,23,39511] (by decide) (by decide)
    (consP h2 (consP h23 (consP h39511 (nilP)))) (by decide +kernel)

private theorem h104059 : Nat.Prime 104059 :=
  lucas_prime _ 2 [2,3,3,3,41,47] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h41 (consP h47 (nilP))))))) (by decide +kernel)

private theorem h1327 : Nat.Prime 1327 := trial_prime (by decide +kernel)
private theorem h124739 : Nat.Prime 124739 :=
  lucas_prime _ 2 [2,47,1327] (by decide) (by decide)
    (consP h2 (consP h47 (consP h1327 (nilP)))) (by decide +kernel)

private theorem h103 : Nat.Prime 103 := trial_prime (by decide +kernel)
private theorem h149351 : Nat.Prime 149351 :=
  lucas_prime _ 11 [2,5,5,29,103] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h29 (consP h103 (nilP)))))) (by decide +kernel)

private theorem h1153 : Nat.Prime 1153 := trial_prime (by decide +kernel)
private theorem h267497 : Nat.Prime 267497 :=
  lucas_prime _ 3 [2,2,2,29,1153] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h29 (consP h1153 (nilP)))))) (by decide +kernel)

private theorem h173 : Nat.Prime 173 := trial_prime (by decide +kernel)
private theorem h1169827 : Nat.Prime 1169827 :=
  lucas_prime _ 3 [2,3,7,7,23,173] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h7 (consP h23 (consP h173 (nilP))))))) (by decide +kernel)

private theorem h53 : Nat.Prime 53 := trial_prime (by decide +kernel)
private theorem h373 : Nat.Prime 373 := trial_prime (by decide +kernel)
private theorem h632609 : Nat.Prime 632609 :=
  lucas_prime _ 3 [2,2,2,2,2,53,373] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h53 (consP h373 (nilP)))))))) (by decide +kernel)

private theorem h2999 : Nat.Prime 2999 := trial_prime (by decide +kernel)
private theorem h2255249 : Nat.Prime 2255249 :=
  lucas_prime _ 3 [2,2,2,2,47,2999] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h47 (consP h2999 (nilP))))))) (by decide +kernel)

private theorem h131 : Nat.Prime 131 := trial_prime (by decide +kernel)
private theorem h3259 : Nat.Prime 3259 := trial_prime (by decide +kernel)
private theorem h99901387 : Nat.Prime 99901387 :=
  lucas_prime _ 2 [2,3,3,13,131,3259] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h13 (consP h131 (consP h3259 (nilP))))))) (by decide +kernel)

private theorem h999013871 : Nat.Prime 999013871 :=
  lucas_prime _ 11 [2,5,99901387] (by decide) (by decide)
    (consP h2 (consP h5 (consP h99901387 (nilP)))) (by decide +kernel)

private theorem h31 : Nat.Prime 31 := trial_prime (by decide +kernel)
private theorem h227 : Nat.Prime 227 := trial_prime (by decide +kernel)
private theorem h42223 : Nat.Prime 42223 :=
  lucas_prime _ 5 [2,3,31,227] (by decide) (by decide)
    (consP h2 (consP h3 (consP h31 (consP h227 (nilP))))) (by decide +kernel)

private theorem h422231 : Nat.Prime 422231 :=
  lucas_prime _ 37 [2,5,42223] (by decide) (by decide)
    (consP h2 (consP h5 (consP h42223 (nilP)))) (by decide +kernel)

private theorem h7963 : Nat.Prime 7963 :=
  lucas_prime _ 5 [2,3,1327] (by decide) (by decide)
    (consP h2 (consP h3 (consP h1327 (nilP)))) (by decide +kernel)

private theorem h748523 : Nat.Prime 748523 :=
  lucas_prime _ 2 [2,47,7963] (by decide) (by decide)
    (consP h2 (consP h47 (consP h7963 (nilP)))) (by decide +kernel)

private theorem h71 : Nat.Prime 71 := trial_prime (by decide +kernel)
private theorem h331 : Nat.Prime 331 := trial_prime (by decide +kernel)
private theorem h4418189 : Nat.Prime 4418189 :=
  lucas_prime _ 2 [2,2,47,71,331] (by decide) (by decide)
    (consP h2 (consP h2 (consP h47 (consP h71 (consP h331 (nilP)))))) (by decide +kernel)

private theorem h17 : Nat.Prime 17 := trial_prime (by decide +kernel)
private theorem h251 : Nat.Prime 251 := trial_prime (by decide +kernel)
private theorem h1041149 : Nat.Prime 1041149 :=
  lucas_prime _ 2 [2,2,17,61,251] (by decide) (by decide)
    (consP h2 (consP h2 (consP h17 (consP h61 (consP h251 (nilP)))))) (by decide +kernel)

private theorem h2803 : Nat.Prime 2803 := trial_prime (by decide +kernel)
private theorem h28031 : Nat.Prime 28031 :=
  lucas_prime _ 19 [2,5,2803] (by decide) (by decide)
    (consP h2 (consP h5 (consP h2803 (nilP)))) (by decide +kernel)

private theorem h2859163 : Nat.Prime 2859163 :=
  lucas_prime _ 2 [2,3,17,28031] (by decide) (by decide)
    (consP h2 (consP h3 (consP h17 (consP h28031 (nilP))))) (by decide +kernel)

private theorem h113 : Nat.Prime 113 := trial_prime (by decide +kernel)
private theorem h39551 : Nat.Prime 39551 :=
  lucas_prime _ 7 [2,5,5,7,113] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h7 (consP h113 (nilP)))))) (by decide +kernel)

private theorem h1028327 : Nat.Prime 1028327 :=
  lucas_prime _ 5 [2,13,39551] (by decide) (by decide)
    (consP h2 (consP h13 (consP h39551 (nilP)))) (by decide +kernel)

private theorem h14396579 : Nat.Prime 14396579 :=
  lucas_prime _ 2 [2,7,1028327] (by decide) (by decide)
    (consP h2 (consP h7 (consP h1028327 (nilP)))) (by decide +kernel)

private theorem h32491 : Nat.Prime 32491 :=
  lucas_prime _ 2 [2,3,3,5,19,19] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h5 (consP h19 (consP h19 (nilP))))))) (by decide +kernel)

private theorem h1689533 : Nat.Prime 1689533 :=
  lucas_prime _ 2 [2,2,13,32491] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h32491 (nilP))))) (by decide +kernel)

private theorem h431 : Nat.Prime 431 := trial_prime (by decide +kernel)
private theorem h1531 : Nat.Prime 1531 := trial_prime (by decide +kernel)
private theorem h1319723 : Nat.Prime 1319723 :=
  lucas_prime _ 2 [2,431,1531] (by decide) (by decide)
    (consP h2 (consP h431 (consP h1531 (nilP)))) (by decide +kernel)

private theorem h761 : Nat.Prime 761 := trial_prime (by decide +kernel)
private theorem h225257 : Nat.Prime 225257 :=
  lucas_prime _ 3 [2,2,2,37,761] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h37 (consP h761 (nilP)))))) (by decide +kernel)

private theorem h4054627 : Nat.Prime 4054627 :=
  lucas_prime _ 2 [2,3,3,225257] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h225257 (nilP))))) (by decide +kernel)

private theorem h16218509 : Nat.Prime 16218509 :=
  lucas_prime _ 2 [2,2,4054627] (by decide) (by decide)
    (consP h2 (consP h2 (consP h4054627 (nilP)))) (by decide +kernel)

private theorem h32437019 : Nat.Prime 32437019 :=
  lucas_prime _ 2 [2,16218509] (by decide) (by decide)
    (consP h2 (consP h16218509 (nilP))) (by decide +kernel)

private theorem h4937 : Nat.Prime 4937 := trial_prime (by decide +kernel)
private theorem h208489511 : Nat.Prime 208489511 :=
  lucas_prime _ 29 [2,5,41,103,4937] (by decide) (by decide)
    (consP h2 (consP h5 (consP h41 (consP h103 (consP h4937 (nilP)))))) (by decide +kernel)

private theorem h1063 : Nat.Prime 1063 := trial_prime (by decide +kernel)
private theorem h5268229 : Nat.Prime 5268229 :=
  lucas_prime _ 2 [2,2,3,7,59,1063] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h59 (consP h1063 (nilP))))))) (by decide +kernel)

private theorem h11 : Nat.Prime 11 := trial_prime (by decide +kernel)
private theorem h97 : Nat.Prime 97 := trial_prime (by decide +kernel)
private theorem h8537 : Nat.Prime 8537 :=
  lucas_prime _ 3 [2,2,2,11,97] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h11 (consP h97 (nilP)))))) (by decide +kernel)

private theorem h27697 : Nat.Prime 27697 :=
  lucas_prime _ 5 [2,2,2,2,3,577] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h577 (nilP))))))) (by decide +kernel)

private theorem h472898579 : Nat.Prime 472898579 :=
  lucas_prime _ 2 [2,8537,27697] (by decide) (by decide)
    (consP h2 (consP h8537 (consP h27697 (nilP)))) (by decide +kernel)

private theorem h211 : Nat.Prime 211 := trial_prime (by decide +kernel)
private theorem h10169 : Nat.Prime 10169 :=
  lucas_prime _ 3 [2,2,2,31,41] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h31 (consP h41 (nilP)))))) (by decide +kernel)

private theorem h4291319 : Nat.Prime 4291319 :=
  lucas_prime _ 7 [2,211,10169] (by decide) (by decide)
    (consP h2 (consP h211 (consP h10169 (nilP)))) (by decide +kernel)

private theorem h4051 : Nat.Prime 4051 := trial_prime (by decide +kernel)
private theorem h89123 : Nat.Prime 89123 :=
  lucas_prime _ 5 [2,11,4051] (by decide) (by decide)
    (consP h2 (consP h11 (consP h4051 (nilP)))) (by decide +kernel)

private theorem h178247 : Nat.Prime 178247 :=
  lucas_prime _ 5 [2,89123] (by decide) (by decide)
    (consP h2 (consP h89123 (nilP))) (by decide +kernel)

private theorem h2495459 : Nat.Prime 2495459 :=
  lucas_prime _ 2 [2,7,178247] (by decide) (by decide)
    (consP h2 (consP h7 (consP h178247 (nilP)))) (by decide +kernel)

private theorem h4990919 : Nat.Prime 4990919 :=
  lucas_prime _ 13 [2,2495459] (by decide) (by decide)
    (consP h2 (consP h2495459 (nilP))) (by decide +kernel)

private theorem h137 : Nat.Prime 137 := trial_prime (by decide +kernel)
private theorem h4703 : Nat.Prime 4703 := trial_prime (by decide +kernel)
private theorem h3865867 : Nat.Prime 3865867 :=
  lucas_prime _ 3 [2,3,137,4703] (by decide) (by decide)
    (consP h2 (consP h3 (consP h137 (consP h4703 (nilP))))) (by decide +kernel)

private theorem h2371 : Nat.Prime 2371 := trial_prime (by decide +kernel)
private theorem h52163 : Nat.Prime 52163 :=
  lucas_prime _ 2 [2,11,2371] (by decide) (by decide)
    (consP h2 (consP h11 (consP h2371 (nilP)))) (by decide +kernel)

private theorem h4486019 : Nat.Prime 4486019 :=
  lucas_prime _ 2 [2,43,52163] (by decide) (by decide)
    (consP h2 (consP h43 (consP h52163 (nilP)))) (by decide +kernel)

private theorem h79 : Nat.Prime 79 := trial_prime (by decide +kernel)
private theorem h31601 : Nat.Prime 31601 :=
  lucas_prime _ 3 [2,2,2,2,5,5,79] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h5 (consP h79 (nilP)))))))) (by decide +kernel)

private theorem h3033697 : Nat.Prime 3033697 :=
  lucas_prime _ 5 [2,2,2,2,2,3,31601] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h31601 (nilP)))))))) (by decide +kernel)

private theorem h18202183 : Nat.Prime 18202183 :=
  lucas_prime _ 3 [2,3,3033697] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3033697 (nilP)))) (by decide +kernel)

private theorem h7057 : Nat.Prime 7057 :=
  lucas_prime _ 5 [2,2,2,2,3,3,7,7] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h7 (consP h7 (nilP))))))))) (by decide +kernel)

private theorem h282281 : Nat.Prime 282281 :=
  lucas_prime _ 3 [2,2,2,5,7057] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h7057 (nilP)))))) (by decide +kernel)

private theorem h9032993 : Nat.Prime 9032993 :=
  lucas_prime _ 3 [2,2,2,2,2,282281] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h282281 (nilP))))))) (by decide +kernel)

private theorem h521 : Nat.Prime 521 := trial_prime (by decide +kernel)
private theorem h1354601 : Nat.Prime 1354601 :=
  lucas_prime _ 3 [2,2,2,5,5,13,521] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h5 (consP h13 (consP h521 (nilP)))))))) (by decide +kernel)

private theorem h24382819 : Nat.Prime 24382819 :=
  lucas_prime _ 2 [2,3,3,1354601] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h1354601 (nilP))))) (by decide +kernel)

private theorem h151 : Nat.Prime 151 := trial_prime (by decide +kernel)
private theorem h191 : Nat.Prime 191 := trial_prime (by decide +kernel)
private theorem h829 : Nat.Prime 829 := trial_prime (by decide +kernel)
private theorem h1195459451 : Nat.Prime 1195459451 :=
  lucas_prime _ 2 [2,5,5,151,191,829] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h151 (consP h191 (consP h829 (nilP))))))) (by decide +kernel)

private theorem h2297 : Nat.Prime 2297 := trial_prime (by decide +kernel)
private theorem h3709 : Nat.Prime 3709 := trial_prime (by decide +kernel)
private theorem h51117439 : Nat.Prime 51117439 :=
  lucas_prime _ 3 [2,3,2297,3709] (by decide) (by decide)
    (consP h2 (consP h3 (consP h2297 (consP h3709 (nilP))))) (by decide +kernel)

private theorem h313 : Nat.Prime 313 := trial_prime (by decide +kernel)
private theorem h16903 : Nat.Prime 16903 :=
  lucas_prime _ 3 [2,3,3,3,313] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h313 (nilP)))))) (by decide +kernel)

private theorem h80390669 : Nat.Prime 80390669 :=
  lucas_prime _ 2 [2,2,29,41,16903] (by decide) (by decide)
    (consP h2 (consP h2 (consP h29 (consP h41 (consP h16903 (nilP)))))) (by decide +kernel)

private theorem h3697 : Nat.Prime 3697 := trial_prime (by decide +kernel)
private theorem h7719337 : Nat.Prime 7719337 :=
  lucas_prime _ 5 [2,2,2,3,3,29,3697] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h29 (consP h3697 (nilP)))))))) (by decide +kernel)

private theorem h30877349 : Nat.Prime 30877349 :=
  lucas_prime _ 2 [2,2,7719337] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7719337 (nilP)))) (by decide +kernel)

private theorem h109 : Nat.Prime 109 := trial_prime (by decide +kernel)
private theorem h1193 : Nat.Prime 1193 := trial_prime (by decide +kernel)
private theorem h21326069 : Nat.Prime 21326069 :=
  lucas_prime _ 2 [2,2,41,109,1193] (by decide) (by decide)
    (consP h2 (consP h2 (consP h41 (consP h109 (consP h1193 (nilP)))))) (by decide +kernel)

private theorem h12263903 : Nat.Prime 12263903 :=
  lucas_prime _ 5 [2,7,17,227,227] (by decide) (by decide)
    (consP h2 (consP h7 (consP h17 (consP h227 (consP h227 (nilP)))))) (by decide +kernel)

private theorem h24527807 : Nat.Prime 24527807 :=
  lucas_prime _ 5 [2,12263903] (by decide) (by decide)
    (consP h2 (consP h12263903 (nilP))) (by decide +kernel)

private theorem h1709 : Nat.Prime 1709 := trial_prime (by decide +kernel)
private theorem h4177 : Nat.Prime 4177 := trial_prime (by decide +kernel)
private theorem h317453 : Nat.Prime 317453 :=
  lucas_prime _ 2 [2,2,19,4177] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h4177 (nilP))))) (by decide +kernel)

private theorem h2170108709 : Nat.Prime 2170108709 :=
  lucas_prime _ 2 [2,2,1709,317453] (by decide) (by decide)
    (consP h2 (consP h2 (consP h1709 (consP h317453 (nilP))))) (by decide +kernel)

private theorem h212873 : Nat.Prime 212873 :=
  lucas_prime _ 3 [2,2,2,11,41,59] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h11 (consP h41 (consP h59 (nilP))))))) (by decide +kernel)

private theorem h32356697 : Nat.Prime 32356697 :=
  lucas_prime _ 3 [2,2,2,19,212873] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h19 (consP h212873 (nilP)))))) (by decide +kernel)

private theorem h379 : Nat.Prime 379 := trial_prime (by decide +kernel)
private theorem h15161 : Nat.Prime 15161 :=
  lucas_prime _ 3 [2,2,2,5,379] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h379 (nilP)))))) (by decide +kernel)

private theorem h12371377 : Nat.Prime 12371377 :=
  lucas_prime _ 10 [2,2,2,2,3,17,15161] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h17 (consP h15161 (nilP)))))))) (by decide +kernel)

private theorem h3943 : Nat.Prime 3943 := trial_prime (by decide +kernel)
private theorem h1979387 : Nat.Prime 1979387 :=
  lucas_prime _ 2 [2,251,3943] (by decide) (by decide)
    (consP h2 (consP h251 (consP h3943 (nilP)))) (by decide +kernel)

private theorem h368866684999 : Nat.Prime 368866684999 :=
  lucas_prime _ 3 [2,3,3,3,7,17,29,1979387] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h7 (consP h17 (consP h29 (consP h1979387 (nilP))))))))) (by decide +kernel)

private theorem h61751 : Nat.Prime 61751 :=
  lucas_prime _ 7 [2,5,5,5,13,19] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h5 (consP h13 (consP h19 (nilP))))))) (by decide +kernel)

private theorem h123503 : Nat.Prime 123503 :=
  lucas_prime _ 5 [2,61751] (by decide) (by decide)
    (consP h2 (consP h61751 (nilP))) (by decide +kernel)

private theorem h121773959 : Nat.Prime 121773959 :=
  lucas_prime _ 13 [2,17,29,123503] (by decide) (by decide)
    (consP h2 (consP h17 (consP h29 (consP h123503 (nilP))))) (by decide +kernel)

private theorem h243547919 : Nat.Prime 243547919 :=
  lucas_prime _ 17 [2,121773959] (by decide) (by decide)
    (consP h2 (consP h121773959 (nilP))) (by decide +kernel)

private theorem h1117 : Nat.Prime 1117 := trial_prime (by decide +kernel)
private theorem h78191 : Nat.Prime 78191 :=
  lucas_prime _ 11 [2,5,7,1117] (by decide) (by decide)
    (consP h2 (consP h5 (consP h7 (consP h1117 (nilP))))) (by decide +kernel)

private theorem h92890909 : Nat.Prime 92890909 :=
  lucas_prime _ 2 [2,2,3,3,3,11,78191] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h11 (consP h78191 (nilP)))))))) (by decide +kernel)

private theorem h163 : Nat.Prime 163 := trial_prime (by decide +kernel)
private theorem h9397 : Nat.Prime 9397 :=
  lucas_prime _ 2 [2,2,3,3,3,3,29] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h29 (nilP)))))))) (by decide +kernel)

private theorem h318595889 : Nat.Prime 318595889 :=
  lucas_prime _ 3 [2,2,2,2,13,163,9397] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h13 (consP h163 (consP h9397 (nilP)))))))) (by decide +kernel)

private theorem h3449 : Nat.Prime 3449 := trial_prime (by decide +kernel)
private theorem h47509554223 : Nat.Prime 47509554223 :=
  lucas_prime _ 3 [2,3,3,13,37,37,43,3449] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h13 (consP h37 (consP h37 (consP h43 (consP h3449 (nilP))))))))) (by decide +kernel)

private theorem h89 : Nat.Prime 89 := trial_prime (by decide +kernel)
private theorem h2161 : Nat.Prime 2161 := trial_prime (by decide +kernel)
private theorem h21611 : Nat.Prime 21611 :=
  lucas_prime _ 2 [2,5,2161] (by decide) (by decide)
    (consP h2 (consP h5 (consP h2161 (nilP)))) (by decide +kernel)

private theorem h43223 : Nat.Prime 43223 :=
  lucas_prime _ 5 [2,21611] (by decide) (by decide)
    (consP h2 (consP h21611 (nilP))) (by decide +kernel)

private theorem h23081083 : Nat.Prime 23081083 :=
  lucas_prime _ 2 [2,3,89,43223] (by decide) (by decide)
    (consP h2 (consP h3 (consP h89 (consP h43223 (nilP))))) (by decide +kernel)

private theorem h138486499 : Nat.Prime 138486499 :=
  lucas_prime _ 3 [2,3,23081083] (by decide) (by decide)
    (consP h2 (consP h3 (consP h23081083 (nilP)))) (by decide +kernel)

private theorem h6553 : Nat.Prime 6553 :=
  lucas_prime _ 10 [2,2,2,3,3,7,13] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h7 (consP h13 (nilP)))))))) (by decide +kernel)

private theorem h11244949 : Nat.Prime 11244949 :=
  lucas_prime _ 6 [2,2,3,11,13,6553] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h11 (consP h13 (consP h6553 (nilP))))))) (by decide +kernel)

private theorem h1326903983 : Nat.Prime 1326903983 :=
  lucas_prime _ 5 [2,59,11244949] (by decide) (by decide)
    (consP h2 (consP h59 (consP h11244949 (nilP)))) (by decide +kernel)

private theorem h199 : Nat.Prime 199 := trial_prime (by decide +kernel)
private theorem h887 : Nat.Prime 887 := trial_prime (by decide +kernel)
private theorem h36008653 : Nat.Prime 36008653 :=
  lucas_prime _ 5 [2,2,3,17,199,887] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h17 (consP h199 (consP h887 (nilP))))))) (by decide +kernel)

private theorem h491 : Nat.Prime 491 := trial_prime (by decide +kernel)
private theorem h2447 : Nat.Prime 2447 := trial_prime (by decide +kernel)
private theorem h19577 : Nat.Prime 19577 :=
  lucas_prime _ 3 [2,2,2,2447] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2447 (nilP))))) (by decide +kernel)

private theorem h615187649 : Nat.Prime 615187649 :=
  lucas_prime _ 3 [2,2,2,2,2,2,491,19577] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h491 (consP h19577 (nilP))))))))) (by decide +kernel)

private theorem h277 : Nat.Prime 277 := trial_prime (by decide +kernel)
private theorem h5851 : Nat.Prime 5851 :=
  lucas_prime _ 2 [2,3,3,5,5,13] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h5 (consP h5 (consP h13 (nilP))))))) (by decide +kernel)

private theorem h233384689 : Nat.Prime 233384689 :=
  lucas_prime _ 7 [2,2,2,2,3,3,277,5851] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h277 (consP h5851 (nilP))))))))) (by decide +kernel)

private theorem h1373 : Nat.Prime 1373 := trial_prime (by decide +kernel)
private theorem h4603 : Nat.Prime 4603 := trial_prime (by decide +kernel)
private theorem h265436599 : Nat.Prime 265436599 :=
  lucas_prime _ 3 [2,3,7,1373,4603] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h1373 (consP h4603 (nilP)))))) (by decide +kernel)

private theorem h5477 : Nat.Prime 5477 :=
  lucas_prime _ 2 [2,2,37,37] (by decide) (by decide)
    (consP h2 (consP h2 (consP h37 (consP h37 (nilP))))) (by decide +kernel)

private theorem h920137 : Nat.Prime 920137 :=
  lucas_prime _ 20 [2,2,2,3,7,5477] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h7 (consP h5477 (nilP))))))) (by decide +kernel)

private theorem h3680549 : Nat.Prime 3680549 :=
  lucas_prime _ 2 [2,2,920137] (by decide) (by decide)
    (consP h2 (consP h2 (consP h920137 (nilP)))) (by decide +kernel)

private theorem h3378743983 : Nat.Prime 3378743983 :=
  lucas_prime _ 5 [2,3,3,3,17,3680549] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h17 (consP h3680549 (nilP))))))) (by decide +kernel)

private theorem h41231 : Nat.Prime 41231 :=
  lucas_prime _ 7 [2,5,7,19,31] (by decide) (by decide)
    (consP h2 (consP h5 (consP h7 (consP h19 (consP h31 (nilP)))))) (by decide +kernel)

private theorem h68525923 : Nat.Prime 68525923 :=
  lucas_prime _ 2 [2,3,277,41231] (by decide) (by decide)
    (consP h2 (consP h3 (consP h277 (consP h41231 (nilP))))) (by decide +kernel)

private theorem h3911 : Nat.Prime 3911 := trial_prime (by decide +kernel)
private theorem h7823 : Nat.Prime 7823 :=
  lucas_prime _ 5 [2,3911] (by decide) (by decide)
    (consP h2 (consP h3911 (nilP))) (by decide +kernel)

private theorem h23672399 : Nat.Prime 23672399 :=
  lucas_prime _ 7 [2,17,89,7823] (by decide) (by decide)
    (consP h2 (consP h17 (consP h89 (consP h7823 (nilP))))) (by decide +kernel)

private theorem h48765141941 : Nat.Prime 48765141941 :=
  lucas_prime _ 2 [2,2,5,103,23672399] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h103 (consP h23672399 (nilP)))))) (by decide +kernel)

private theorem h239 : Nat.Prime 239 := trial_prime (by decide +kernel)
private theorem h243781 : Nat.Prime 243781 :=
  lucas_prime _ 6 [2,2,3,5,17,239] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h17 (consP h239 (nilP))))))) (by decide +kernel)

private theorem h1323243269 : Nat.Prime 1323243269 :=
  lucas_prime _ 2 [2,2,23,59,243781] (by decide) (by decide)
    (consP h2 (consP h2 (consP h23 (consP h59 (consP h243781 (nilP)))))) (by decide +kernel)

private theorem h181 : Nat.Prime 181 := trial_prime (by decide +kernel)
private theorem h101 : Nat.Prime 101 := trial_prime (by decide +kernel)
private theorem h2393 : Nat.Prime 2393 := trial_prime (by decide +kernel)
private theorem h31903477 : Nat.Prime 31903477 :=
  lucas_prime _ 2 [2,2,3,11,101,2393] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h11 (consP h101 (consP h2393 (nilP))))))) (by decide +kernel)

private theorem h23098117349 : Nat.Prime 23098117349 :=
  lucas_prime _ 2 [2,2,181,31903477] (by decide) (by decide)
    (consP h2 (consP h2 (consP h181 (consP h31903477 (nilP))))) (by decide +kernel)

private theorem h1163 : Nat.Prime 1163 := trial_prime (by decide +kernel)
private theorem h919 : Nat.Prime 919 := trial_prime (by decide +kernel)
private theorem h31247 : Nat.Prime 31247 :=
  lucas_prime _ 5 [2,17,919] (by decide) (by decide)
    (consP h2 (consP h17 (consP h919 (nilP)))) (by decide +kernel)

private theorem h8721662641 : Nat.Prime 8721662641 :=
  lucas_prime _ 21 [2,2,2,2,3,5,1163,31247] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h1163 (consP h31247 (nilP))))))))) (by decide +kernel)

private theorem h2530751 : Nat.Prime 2530751 :=
  lucas_prime _ 11 [2,5,5,5,53,191] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h5 (consP h53 (consP h191 (nilP))))))) (by decide +kernel)

private theorem h384674153 : Nat.Prime 384674153 :=
  lucas_prime _ 3 [2,2,2,19,2530751] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h19 (consP h2530751 (nilP)))))) (by decide +kernel)

private theorem h12377 : Nat.Prime 12377 :=
  lucas_prime _ 6 [2,2,2,7,13,17] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h7 (consP h13 (consP h17 (nilP))))))) (by decide +kernel)

private theorem h841637 : Nat.Prime 841637 :=
  lucas_prime _ 2 [2,2,17,12377] (by decide) (by decide)
    (consP h2 (consP h2 (consP h17 (consP h12377 (nilP))))) (by decide +kernel)

private theorem h1595743753 : Nat.Prime 1595743753 :=
  lucas_prime _ 5 [2,2,2,3,79,841637] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h79 (consP h841637 (nilP))))))) (by decide +kernel)

private theorem h457 : Nat.Prime 457 := trial_prime (by decide +kernel)
private theorem h24603053 : Nat.Prime 24603053 :=
  lucas_prime _ 2 [2,2,43,313,457] (by decide) (by decide)
    (consP h2 (consP h2 (consP h43 (consP h313 (consP h457 (nilP)))))) (by decide +kernel)

private theorem h492061061 : Nat.Prime 492061061 :=
  lucas_prime _ 2 [2,2,5,24603053] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h24603053 (nilP))))) (by decide +kernel)

private theorem h4967 : Nat.Prime 4967 := trial_prime (by decide +kernel)
private theorem h29803 : Nat.Prime 29803 :=
  lucas_prime _ 7 [2,3,4967] (by decide) (by decide)
    (consP h2 (consP h3 (consP h4967 (nilP)))) (by decide +kernel)

private theorem h476849 : Nat.Prime 476849 :=
  lucas_prime _ 3 [2,2,2,2,29803] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h29803 (nilP)))))) (by decide +kernel)

private theorem h2378522813 : Nat.Prime 2378522813 :=
  lucas_prime _ 2 [2,2,29,43,476849] (by decide) (by decide)
    (consP h2 (consP h2 (consP h29 (consP h43 (consP h476849 (nilP)))))) (by decide +kernel)

private theorem h14271136879 : Nat.Prime 14271136879 :=
  lucas_prime _ 3 [2,3,2378522813] (by decide) (by decide)
    (consP h2 (consP h3 (consP h2378522813 (nilP)))) (by decide +kernel)

private theorem h9871 : Nat.Prime 9871 :=
  lucas_prime _ 3 [2,3,5,7,47] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h7 (consP h47 (nilP)))))) (by decide +kernel)

private theorem h13339 : Nat.Prime 13339 :=
  lucas_prime _ 2 [2,3,3,3,13,19] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h13 (consP h19 (nilP))))))) (by decide +kernel)

private theorem h80581592629 : Nat.Prime 80581592629 :=
  lucas_prime _ 6 [2,2,3,3,17,9871,13339] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h17 (consP h9871 (consP h13339 (nilP)))))))) (by decide +kernel)

private theorem h1663 : Nat.Prime 1663 := trial_prime (by decide +kernel)
private theorem h3089 : Nat.Prime 3089 := trial_prime (by decide +kernel)
private theorem h98849 : Nat.Prime 98849 :=
  lucas_prime _ 3 [2,2,2,2,2,3089] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3089 (nilP))))))) (by decide +kernel)

private theorem h31890862079 : Nat.Prime 31890862079 :=
  lucas_prime _ 13 [2,97,1663,98849] (by decide) (by decide)
    (consP h2 (consP h97 (consP h1663 (consP h98849 (nilP))))) (by decide +kernel)

private theorem h443 : Nat.Prime 443 := trial_prime (by decide +kernel)
private theorem h5897 : Nat.Prime 5897 :=
  lucas_prime _ 3 [2,2,2,11,67] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h11 (consP h67 (nilP)))))) (by decide +kernel)

private theorem h15674227 : Nat.Prime 15674227 :=
  lucas_prime _ 2 [2,3,443,5897] (by decide) (by decide)
    (consP h2 (consP h3 (consP h443 (consP h5897 (nilP))))) (by decide +kernel)

private theorem h532923719 : Nat.Prime 532923719 :=
  lucas_prime _ 11 [2,17,15674227] (by decide) (by decide)
    (consP h2 (consP h17 (consP h15674227 (nilP)))) (by decide +kernel)

private theorem h1483 : Nat.Prime 1483 := trial_prime (by decide +kernel)
private theorem h1217 : Nat.Prime 1217 := trial_prime (by decide +kernel)
private theorem h433253 : Nat.Prime 433253 :=
  lucas_prime _ 2 [2,2,89,1217] (by decide) (by decide)
    (consP h2 (consP h2 (consP h89 (consP h1217 (nilP))))) (by decide +kernel)

private theorem h12997591 : Nat.Prime 12997591 :=
  lucas_prime _ 3 [2,3,5,433253] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h433253 (nilP))))) (by decide +kernel)

private theorem h115652564719 : Nat.Prime 115652564719 :=
  lucas_prime _ 3 [2,3,1483,12997591] (by decide) (by decide)
    (consP h2 (consP h3 (consP h1483 (consP h12997591 (nilP))))) (by decide +kernel)

private theorem h149 : Nat.Prime 149 := trial_prime (by decide +kernel)
private theorem h12517 : Nat.Prime 12517 :=
  lucas_prime _ 6 [2,2,3,7,149] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h149 (nilP)))))) (by decide +kernel)

private theorem h4881631 : Nat.Prime 4881631 :=
  lucas_prime _ 3 [2,3,5,13,12517] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h13 (consP h12517 (nilP)))))) (by decide +kernel)

private theorem h1015379249 : Nat.Prime 1015379249 :=
  lucas_prime _ 3 [2,2,2,2,13,4881631] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h13 (consP h4881631 (nilP))))))) (by decide +kernel)

private theorem h1747 : Nat.Prime 1747 := trial_prime (by decide +kernel)
private theorem h269039 : Nat.Prime 269039 :=
  lucas_prime _ 7 [2,7,11,1747] (by decide) (by decide)
    (consP h2 (consP h7 (consP h11 (consP h1747 (nilP))))) (by decide +kernel)

private theorem h1143415751 : Nat.Prime 1143415751 :=
  lucas_prime _ 11 [2,5,5,5,17,269039] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h5 (consP h17 (consP h269039 (nilP))))))) (by decide +kernel)

private theorem h3677 : Nat.Prime 3677 := trial_prime (by decide +kernel)
private theorem h4289 : Nat.Prime 4289 := trial_prime (by decide +kernel)
private theorem h874957 : Nat.Prime 874957 :=
  lucas_prime _ 2 [2,2,3,17,4289] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h17 (consP h4289 (nilP)))))) (by decide +kernel)

private theorem h6434433779 : Nat.Prime 6434433779 :=
  lucas_prime _ 2 [2,3677,874957] (by decide) (by decide)
    (consP h2 (consP h3677 (consP h874957 (nilP)))) (by decide +kernel)

private theorem h631 : Nat.Prime 631 := trial_prime (by decide +kernel)
private theorem h881 : Nat.Prime 881 := trial_prime (by decide +kernel)
private theorem h54479279 : Nat.Prime 54479279 :=
  lucas_prime _ 7 [2,7,7,631,881] (by decide) (by decide)
    (consP h2 (consP h7 (consP h7 (consP h631 (consP h881 (nilP)))))) (by decide +kernel)

private theorem h435834233 : Nat.Prime 435834233 :=
  lucas_prime _ 3 [2,2,2,54479279] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h54479279 (nilP))))) (by decide +kernel)

private theorem h27021722447 : Nat.Prime 27021722447 :=
  lucas_prime _ 5 [2,31,435834233] (by decide) (by decide)
    (consP h2 (consP h31 (consP h435834233 (nilP)))) (by decide +kernel)

private theorem h21601 : Nat.Prime 21601 :=
  lucas_prime _ 7 [2,2,2,2,2,3,3,3,5,5] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h5 (consP h5 (nilP))))))))))) (by decide +kernel)

private theorem h727 : Nat.Prime 727 := trial_prime (by decide +kernel)
private theorem h43064573 : Nat.Prime 43064573 :=
  lucas_prime _ 2 [2,2,59,251,727] (by decide) (by decide)
    (consP h2 (consP h2 (consP h59 (consP h251 (consP h727 (nilP)))))) (by decide +kernel)

private theorem h24186183875699 : Nat.Prime 24186183875699 :=
  lucas_prime _ 2 [2,13,21601,43064573] (by decide) (by decide)
    (consP h2 (consP h13 (consP h21601 (consP h43064573 (nilP))))) (by decide +kernel)

private theorem h167 : Nat.Prime 167 := trial_prime (by decide +kernel)
private theorem h93187 : Nat.Prime 93187 :=
  lucas_prime _ 3 [2,3,3,31,167] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h31 (consP h167 (nilP)))))) (by decide +kernel)

private theorem h1066804777 : Nat.Prime 1066804777 :=
  lucas_prime _ 5 [2,2,2,3,3,3,53,93187] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h53 (consP h93187 (nilP))))))))) (by decide +kernel)

private theorem h4267219109 : Nat.Prime 4267219109 :=
  lucas_prime _ 2 [2,2,1066804777] (by decide) (by decide)
    (consP h2 (consP h2 (consP h1066804777 (nilP)))) (by decide +kernel)

private theorem h4229 : Nat.Prime 4229 := trial_prime (by decide +kernel)
private theorem h2567442817 : Nat.Prime 2567442817 :=
  lucas_prime _ 5 [2,2,2,2,2,2,2,3,3,17,31,4229] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h17 (consP h31 (consP h4229 (nilP))))))))))))) (by decide +kernel)

private theorem h10269771269 : Nat.Prime 10269771269 :=
  lucas_prime _ 2 [2,2,2567442817] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2567442817 (nilP)))) (by decide +kernel)

private theorem h2203 : Nat.Prime 2203 := trial_prime (by decide +kernel)
private theorem h13219 : Nat.Prime 13219 :=
  lucas_prime _ 3 [2,3,2203] (by decide) (by decide)
    (consP h2 (consP h3 (consP h2203 (nilP)))) (by decide +kernel)

private theorem h76855267 : Nat.Prime 76855267 :=
  lucas_prime _ 5 [2,3,3,17,19,13219] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h17 (consP h19 (consP h13219 (nilP))))))) (by decide +kernel)

private theorem h768552671 : Nat.Prime 768552671 :=
  lucas_prime _ 17 [2,5,76855267] (by decide) (by decide)
    (consP h2 (consP h5 (consP h76855267 (nilP)))) (by decide +kernel)

private theorem h263 : Nat.Prime 263 := trial_prime (by decide +kernel)
private theorem h1087 : Nat.Prime 1087 := trial_prime (by decide +kernel)
private theorem h524877517 : Nat.Prime 524877517 :=
  lucas_prime _ 5 [2,2,3,3,3,17,263,1087] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h17 (consP h263 (consP h1087 (nilP))))))))) (by decide +kernel)

private theorem h24144365783 : Nat.Prime 24144365783 :=
  lucas_prime _ 5 [2,23,524877517] (by decide) (by decide)
    (consP h2 (consP h23 (consP h524877517 (nilP)))) (by decide +kernel)

private theorem h48288731567 : Nat.Prime 48288731567 :=
  lucas_prime _ 5 [2,24144365783] (by decide) (by decide)
    (consP h2 (consP h24144365783 (nilP))) (by decide +kernel)

private theorem h3323 : Nat.Prime 3323 := trial_prime (by decide +kernel)
private theorem h41039 : Nat.Prime 41039 :=
  lucas_prime _ 11 [2,17,17,71] (by decide) (by decide)
    (consP h2 (consP h17 (consP h17 (consP h71 (nilP))))) (by decide +kernel)

private theorem h10637062567 : Nat.Prime 10637062567 :=
  lucas_prime _ 6 [2,3,13,3323,41039] (by decide) (by decide)
    (consP h2 (consP h3 (consP h13 (consP h3323 (consP h41039 (nilP)))))) (by decide +kernel)

private theorem h257 : Nat.Prime 257 := trial_prime (by decide +kernel)
private theorem h2273 : Nat.Prime 2273 := trial_prime (by decide +kernel)
private theorem h891017 : Nat.Prime 891017 :=
  lucas_prime _ 3 [2,2,2,7,7,2273] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h7 (consP h7 (consP h2273 (nilP))))))) (by decide +kernel)

private theorem h32516774399 : Nat.Prime 32516774399 :=
  lucas_prime _ 7 [2,71,257,891017] (by decide) (by decide)
    (consP h2 (consP h71 (consP h257 (consP h891017 (nilP))))) (by decide +kernel)

private theorem h2503 : Nat.Prime 2503 := trial_prime (by decide +kernel)
private theorem h1123 : Nat.Prime 1123 := trial_prime (by decide +kernel)
private theorem h40429 : Nat.Prime 40429 :=
  lucas_prime _ 14 [2,2,3,3,1123] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h1123 (nilP)))))) (by decide +kernel)

private theorem h889439 : Nat.Prime 889439 :=
  lucas_prime _ 11 [2,11,40429] (by decide) (by decide)
    (consP h2 (consP h11 (consP h40429 (nilP)))) (by decide +kernel)

private theorem h1778879 : Nat.Prime 1778879 :=
  lucas_prime _ 7 [2,889439] (by decide) (by decide)
    (consP h2 (consP h889439 (nilP))) (by decide +kernel)

private theorem h26715204823 : Nat.Prime 26715204823 :=
  lucas_prime _ 5 [2,3,2503,1778879] (by decide) (by decide)
    (consP h2 (consP h3 (consP h2503 (consP h1778879 (nilP))))) (by decide +kernel)

private theorem h317 : Nat.Prime 317 := trial_prime (by decide +kernel)
private theorem h32969 : Nat.Prime 32969 :=
  lucas_prime _ 3 [2,2,2,13,317] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h13 (consP h317 (nilP)))))) (by decide +kernel)

private theorem h2719612811 : Nat.Prime 2719612811 :=
  lucas_prime _ 2 [2,5,73,113,32969] (by decide) (by decide)
    (consP h2 (consP h5 (consP h73 (consP h113 (consP h32969 (nilP)))))) (by decide +kernel)

private theorem h11411 : Nat.Prime 11411 :=
  lucas_prime _ 7 [2,5,7,163] (by decide) (by decide)
    (consP h2 (consP h5 (consP h7 (consP h163 (nilP))))) (by decide +kernel)

private theorem h296687 : Nat.Prime 296687 :=
  lucas_prime _ 5 [2,13,11411] (by decide) (by decide)
    (consP h2 (consP h13 (consP h11411 (nilP)))) (by decide +kernel)

private theorem h1522004311 : Nat.Prime 1522004311 :=
  lucas_prime _ 7 [2,3,3,3,5,19,296687] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h5 (consP h19 (consP h296687 (nilP)))))))) (by decide +kernel)

private theorem h1847 : Nat.Prime 1847 := trial_prime (by decide +kernel)
private theorem h20681 : Nat.Prime 20681 :=
  lucas_prime _ 3 [2,2,2,5,11,47] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h11 (consP h47 (nilP))))))) (by decide +kernel)

private theorem h124087 : Nat.Prime 124087 :=
  lucas_prime _ 3 [2,3,20681] (by decide) (by decide)
    (consP h2 (consP h3 (consP h20681 (nilP)))) (by decide +kernel)

private theorem h50879888959 : Nat.Prime 50879888959 :=
  lucas_prime _ 6 [2,3,37,1847,124087] (by decide) (by decide)
    (consP h2 (consP h3 (consP h37 (consP h1847 (consP h124087 (nilP)))))) (by decide +kernel)

private theorem h2136955336279 : Nat.Prime 2136955336279 :=
  lucas_prime _ 6 [2,3,7,50879888959] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h50879888959 (nilP))))) (by decide +kernel)

private theorem h481807 : Nat.Prime 481807 :=
  lucas_prime _ 3 [2,3,3,13,29,71] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h13 (consP h29 (consP h71 (nilP))))))) (by decide +kernel)

private theorem h28908421 : Nat.Prime 28908421 :=
  lucas_prime _ 6 [2,2,3,5,481807] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h481807 (nilP)))))) (by decide +kernel)

private theorem h28561519949 : Nat.Prime 28561519949 :=
  lucas_prime _ 2 [2,2,13,19,28908421] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h19 (consP h28908421 (nilP)))))) (by decide +kernel)

private theorem h647 : Nat.Prime 647 := trial_prime (by decide +kernel)
private theorem h229 : Nat.Prime 229 := trial_prime (by decide +kernel)
private theorem h5039 : Nat.Prime 5039 :=
  lucas_prime _ 11 [2,11,229] (by decide) (by decide)
    (consP h2 (consP h11 (consP h229 (nilP)))) (by decide +kernel)

private theorem h241873 : Nat.Prime 241873 :=
  lucas_prime _ 10 [2,2,2,2,3,5039] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5039 (nilP))))))) (by decide +kernel)

private theorem h10641444509 : Nat.Prime 10641444509 :=
  lucas_prime _ 2 [2,2,17,647,241873] (by decide) (by decide)
    (consP h2 (consP h2 (consP h17 (consP h647 (consP h241873 (nilP)))))) (by decide +kernel)

private theorem h5381 : Nat.Prime 5381 :=
  lucas_prime _ 3 [2,2,5,269] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h269 (nilP))))) (by decide +kernel)

private theorem h8513 : Nat.Prime 8513 :=
  lucas_prime _ 5 [2,2,2,2,2,2,7,19] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h7 (consP h19 (nilP))))))))) (by decide +kernel)

private theorem h17027 : Nat.Prime 17027 :=
  lucas_prime _ 2 [2,8513] (by decide) (by decide)
    (consP h2 (consP h8513 (nilP))) (by decide +kernel)

private theorem h99868292831 : Nat.Prime 99868292831 :=
  lucas_prime _ 17 [2,5,109,5381,17027] (by decide) (by decide)
    (consP h2 (consP h5 (consP h109 (consP h5381 (consP h17027 (nilP)))))) (by decide +kernel)

private theorem h2207 : Nat.Prime 2207 := trial_prime (by decide +kernel)
private theorem h283 : Nat.Prime 283 := trial_prime (by decide +kernel)
private theorem h45281 : Nat.Prime 45281 :=
  lucas_prime _ 3 [2,2,2,2,2,5,283] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h283 (nilP)))))))) (by decide +kernel)

private theorem h18587941063 : Nat.Prime 18587941063 :=
  lucas_prime _ 23 [2,3,31,2207,45281] (by decide) (by decide)
    (consP h2 (consP h3 (consP h31 (consP h2207 (consP h45281 (nilP)))))) (by decide +kernel)

private theorem h193 : Nat.Prime 193 := trial_prime (by decide +kernel)
private theorem h1997 : Nat.Prime 1997 := trial_prime (by decide +kernel)
private theorem h770843 : Nat.Prime 770843 :=
  lucas_prime _ 2 [2,193,1997] (by decide) (by decide)
    (consP h2 (consP h193 (consP h1997 (nilP)))) (by decide +kernel)

private theorem h1111555607 : Nat.Prime 1111555607 :=
  lucas_prime _ 5 [2,7,103,770843] (by decide) (by decide)
    (consP h2 (consP h7 (consP h103 (consP h770843 (nilP))))) (by decide +kernel)

private theorem h8892444857 : Nat.Prime 8892444857 :=
  lucas_prime _ 3 [2,2,2,1111555607] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h1111555607 (nilP))))) (by decide +kernel)

private theorem h2861 : Nat.Prime 2861 := trial_prime (by decide +kernel)
private theorem h3019 : Nat.Prime 3019 := trial_prime (by decide +kernel)
private theorem h235483 : Nat.Prime 235483 :=
  lucas_prime _ 3 [2,3,13,3019] (by decide) (by decide)
    (consP h2 (consP h3 (consP h13 (consP h3019 (nilP))))) (by decide +kernel)

private theorem h1347433727 : Nat.Prime 1347433727 :=
  lucas_prime _ 5 [2,2861,235483] (by decide) (by decide)
    (consP h2 (consP h2861 (consP h235483 (nilP)))) (by decide +kernel)

private theorem h72761421259 : Nat.Prime 72761421259 :=
  lucas_prime _ 2 [2,3,3,3,1347433727] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h1347433727 (nilP)))))) (by decide +kernel)

private theorem h8273 : Nat.Prime 8273 :=
  lucas_prime _ 3 [2,2,2,2,11,47] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h11 (consP h47 (nilP))))))) (by decide +kernel)

private theorem h87826169 : Nat.Prime 87826169 :=
  lucas_prime _ 3 [2,2,2,1327,8273] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h1327 (consP h8273 (nilP)))))) (by decide +kernel)

private theorem h175652339 : Nat.Prime 175652339 :=
  lucas_prime _ 2 [2,87826169] (by decide) (by decide)
    (consP h2 (consP h87826169 (nilP))) (by decide +kernel)

private theorem h7377398239 : Nat.Prime 7377398239 :=
  lucas_prime _ 6 [2,3,7,175652339] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h175652339 (nilP))))) (by decide +kernel)

private theorem h1913 : Nat.Prime 1913 := trial_prime (by decide +kernel)
private theorem h821 : Nat.Prime 821 := trial_prime (by decide +kernel)
private theorem h16421 : Nat.Prime 16421 :=
  lucas_prime _ 2 [2,2,5,821] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h821 (nilP))))) (by decide +kernel)

private theorem h45235257121 : Nat.Prime 45235257121 :=
  lucas_prime _ 17 [2,2,2,2,2,3,3,5,1913,16421] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h1913 (consP h16421 (nilP))))))))))) (by decide +kernel)

private theorem h2711 : Nat.Prime 2711 := trial_prime (by decide +kernel)
private theorem h86753 : Nat.Prime 86753 :=
  lucas_prime _ 3 [2,2,2,2,2,2711] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2711 (nilP))))))) (by decide +kernel)

private theorem h487 : Nat.Prime 487 := trial_prime (by decide +kernel)
private theorem h282461 : Nat.Prime 282461 :=
  lucas_prime _ 2 [2,2,5,29,487] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h29 (consP h487 (nilP)))))) (by decide +kernel)

private theorem h564923 : Nat.Prime 564923 :=
  lucas_prime _ 2 [2,282461] (by decide) (by decide)
    (consP h2 (consP h282461 (nilP))) (by decide +kernel)

private theorem h1129847 : Nat.Prime 1129847 :=
  lucas_prime _ 5 [2,564923] (by decide) (by decide)
    (consP h2 (consP h564923 (nilP))) (by decide +kernel)

private theorem h1764317102239 : Nat.Prime 1764317102239 :=
  lucas_prime _ 3 [2,3,3,86753,1129847] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h86753 (consP h1129847 (nilP)))))) (by decide +kernel)

private theorem h1033 : Nat.Prime 1033 := trial_prime (by decide +kernel)
private theorem h4337 : Nat.Prime 4337 := trial_prime (by decide +kernel)
private theorem h515572324681 : Nat.Prime 515572324681 :=
  lucas_prime _ 11 [2,2,2,3,5,7,137,1033,4337] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h7 (consP h137 (consP h1033 (consP h4337 (nilP)))))))))) (by decide +kernel)

private theorem h123821 : Nat.Prime 123821 :=
  lucas_prime _ 2 [2,2,5,41,151] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h41 (consP h151 (nilP)))))) (by decide +kernel)

private theorem h4705199 : Nat.Prime 4705199 :=
  lucas_prime _ 7 [2,19,123821] (by decide) (by decide)
    (consP h2 (consP h19 (consP h123821 (nilP)))) (by decide +kernel)

private theorem h9410399 : Nat.Prime 9410399 :=
  lucas_prime _ 11 [2,4705199] (by decide) (by decide)
    (consP h2 (consP h4705199 (nilP))) (by decide +kernel)

private theorem h2841940499 : Nat.Prime 2841940499 :=
  lucas_prime _ 2 [2,151,9410399] (by decide) (by decide)
    (consP h2 (consP h151 (consP h9410399 (nilP)))) (by decide +kernel)

private theorem h5683880999 : Nat.Prime 5683880999 :=
  lucas_prime _ 11 [2,2841940499] (by decide) (by decide)
    (consP h2 (consP h2841940499 (nilP))) (by decide +kernel)

private theorem h5419 : Nat.Prime 5419 :=
  lucas_prime _ 3 [2,3,3,7,43] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h7 (consP h43 (nilP)))))) (by decide +kernel)

private theorem h4573637 : Nat.Prime 4573637 :=
  lucas_prime _ 2 [2,2,211,5419] (by decide) (by decide)
    (consP h2 (consP h2 (consP h211 (consP h5419 (nilP))))) (by decide +kernel)

private theorem h1216587443 : Nat.Prime 1216587443 :=
  lucas_prime _ 2 [2,7,19,4573637] (by decide) (by decide)
    (consP h2 (consP h7 (consP h19 (consP h4573637 (nilP))))) (by decide +kernel)

private theorem h31631273519 : Nat.Prime 31631273519 :=
  lucas_prime _ 17 [2,13,1216587443] (by decide) (by decide)
    (consP h2 (consP h13 (consP h1216587443 (nilP)))) (by decide +kernel)

private theorem h769619 : Nat.Prime 769619 :=
  lucas_prime _ 2 [2,79,4871] (by decide) (by decide)
    (consP h2 (consP h79 (consP h4871 (nilP)))) (by decide +kernel)

private theorem h24627809 : Nat.Prime 24627809 :=
  lucas_prime _ 3 [2,2,2,2,2,769619] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h769619 (nilP))))))) (by decide +kernel)

private theorem h950190126839 : Nat.Prime 950190126839 :=
  lucas_prime _ 7 [2,101,191,24627809] (by decide) (by decide)
    (consP h2 (consP h101 (consP h191 (consP h24627809 (nilP))))) (by decide +kernel)

private theorem h701 : Nat.Prime 701 := trial_prime (by decide +kernel)
private theorem h463 : Nat.Prime 463 := trial_prime (by decide +kernel)
private theorem h44449 : Nat.Prime 44449 :=
  lucas_prime _ 13 [2,2,2,2,2,3,463] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h463 (nilP)))))))) (by decide +kernel)

private theorem h2311349 : Nat.Prime 2311349 :=
  lucas_prime _ 2 [2,2,13,44449] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h44449 (nilP))))) (by decide +kernel)

private theorem h602735101429 : Nat.Prime 602735101429 :=
  lucas_prime _ 2 [2,2,3,31,701,2311349] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h31 (consP h701 (consP h2311349 (nilP))))))) (by decide +kernel)

private theorem h4057 : Nat.Prime 4057 := trial_prime (by decide +kernel)
private theorem h54401 : Nat.Prime 54401 :=
  lucas_prime _ 3 [2,2,2,2,2,2,2,5,5,17] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h5 (consP h17 (nilP))))))))))) (by decide +kernel)

private theorem h108803 : Nat.Prime 108803 :=
  lucas_prime _ 2 [2,54401] (by decide) (by decide)
    (consP h2 (consP h54401 (nilP))) (by decide +kernel)

private theorem h60915100399 : Nat.Prime 60915100399 :=
  lucas_prime _ 3 [2,3,23,4057,108803] (by decide) (by decide)
    (consP h2 (consP h3 (consP h23 (consP h4057 (consP h108803 (nilP)))))) (by decide +kernel)

private theorem h971 : Nat.Prime 971 := trial_prime (by decide +kernel)
private theorem h997 : Nat.Prime 997 := trial_prime (by decide +kernel)
private theorem h1873 : Nat.Prime 1873 := trial_prime (by decide +kernel)
private theorem h14505815609 : Nat.Prime 14505815609 :=
  lucas_prime _ 3 [2,2,2,971,997,1873] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h971 (consP h997 (consP h1873 (nilP))))))) (by decide +kernel)

private theorem h29011631219 : Nat.Prime 29011631219 :=
  lucas_prime _ 2 [2,14505815609] (by decide) (by decide)
    (consP h2 (consP h14505815609 (nilP))) (by decide +kernel)

private theorem h8219 : Nat.Prime 8219 :=
  lucas_prime _ 2 [2,7,587] (by decide) (by decide)
    (consP h2 (consP h7 (consP h587 (nilP)))) (by decide +kernel)

private theorem h53713153999 : Nat.Prime 53713153999 :=
  lucas_prime _ 6 [2,3,3,3,3,3,7,17,113,8219] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h3 (consP h7 (consP h17 (consP h113 (consP h8219 (nilP))))))))))) (by decide +kernel)

private theorem h3889 : Nat.Prime 3889 := trial_prime (by decide +kernel)
private theorem h179 : Nat.Prime 179 := trial_prime (by decide +kernel)
private theorem h66947 : Nat.Prime 66947 :=
  lucas_prime _ 2 [2,11,17,179] (by decide) (by decide)
    (consP h2 (consP h11 (consP h17 (consP h179 (nilP))))) (by decide +kernel)

private theorem h3644996363 : Nat.Prime 3644996363 :=
  lucas_prime _ 2 [2,7,3889,66947] (by decide) (by decide)
    (consP h2 (consP h7 (consP h3889 (consP h66947 (nilP))))) (by decide +kernel)

private theorem h7289992727 : Nat.Prime 7289992727 :=
  lucas_prime _ 5 [2,3644996363] (by decide) (by decide)
    (consP h2 (consP h3644996363 (nilP))) (by decide +kernel)

private theorem h131219869087 : Nat.Prime 131219869087 :=
  lucas_prime _ 6 [2,3,3,7289992727] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h7289992727 (nilP))))) (by decide +kernel)

private theorem h6569 : Nat.Prime 6569 :=
  lucas_prime _ 3 [2,2,2,821] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h821 (nilP))))) (by decide +kernel)

private theorem h147421499 : Nat.Prime 147421499 :=
  lucas_prime _ 2 [2,7,7,229,6569] (by decide) (by decide)
    (consP h2 (consP h7 (consP h7 (consP h229 (consP h6569 (nilP)))))) (by decide +kernel)

private theorem h2063900987 : Nat.Prime 2063900987 :=
  lucas_prime _ 2 [2,7,147421499] (by decide) (by decide)
    (consP h2 (consP h7 (consP h147421499 (nilP)))) (by decide +kernel)

private theorem h1337407839577 : Nat.Prime 1337407839577 :=
  lucas_prime _ 7 [2,2,2,3,3,3,3,2063900987] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h2063900987 (nilP))))))))) (by decide +kernel)

private theorem h757 : Nat.Prime 757 := trial_prime (by decide +kernel)
private theorem h1058287 : Nat.Prime 1058287 :=
  lucas_prime _ 3 [2,3,233,757] (by decide) (by decide)
    (consP h2 (consP h3 (consP h233 (consP h757 (nilP))))) (by decide +kernel)

private theorem h6349723 : Nat.Prime 6349723 :=
  lucas_prime _ 2 [2,3,1058287] (by decide) (by decide)
    (consP h2 (consP h3 (consP h1058287 (nilP)))) (by decide +kernel)

private theorem h14693259023 : Nat.Prime 14693259023 :=
  lucas_prime _ 5 [2,13,89,6349723] (by decide) (by decide)
    (consP h2 (consP h13 (consP h89 (consP h6349723 (nilP))))) (by decide +kernel)

private theorem h1423 : Nat.Prime 1423 := trial_prime (by decide +kernel)
private theorem h8539 : Nat.Prime 8539 :=
  lucas_prime _ 2 [2,3,1423] (by decide) (by decide)
    (consP h2 (consP h3 (consP h1423 (nilP)))) (by decide +kernel)

private theorem h45751 : Nat.Prime 45751 :=
  lucas_prime _ 3 [2,3,5,5,5,61] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h5 (consP h5 (consP h61 (nilP))))))) (by decide +kernel)

private theorem h2200240987649 : Nat.Prime 2200240987649 :=
  lucas_prime _ 3 [2,2,2,2,2,2,2,2,2,11,8539,45751] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h11 (consP h8539 (consP h45751 (nilP))))))))))))) (by decide +kernel)

private theorem h1511 : Nat.Prime 1511 := trial_prime (by decide +kernel)
private theorem h3955799 : Nat.Prime 3955799 :=
  lucas_prime _ 7 [2,7,11,17,1511] (by decide) (by decide)
    (consP h2 (consP h7 (consP h11 (consP h17 (consP h1511 (nilP)))))) (by decide +kernel)

private theorem h90358360759 : Nat.Prime 90358360759 :=
  lucas_prime _ 15 [2,3,3,3,3,3,47,3955799] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h3 (consP h47 (consP h3955799 (nilP))))))))) (by decide +kernel)

private theorem h691 : Nat.Prime 691 := trial_prime (by decide +kernel)
private theorem h8293 : Nat.Prime 8293 :=
  lucas_prime _ 2 [2,2,3,691] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h691 (nilP))))) (by decide +kernel)

private theorem h42697 : Nat.Prime 42697 :=
  lucas_prime _ 5 [2,2,2,3,3,593] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h593 (nilP))))))) (by decide +kernel)

private theorem h38241311869 : Nat.Prime 38241311869 :=
  lucas_prime _ 2 [2,2,3,3,3,8293,42697] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h8293 (consP h42697 (nilP)))))))) (by decide +kernel)

private theorem h841308861119 : Nat.Prime 841308861119 :=
  lucas_prime _ 11 [2,11,38241311869] (by decide) (by decide)
    (consP h2 (consP h11 (consP h38241311869 (nilP)))) (by decide +kernel)

private theorem h6691 : Nat.Prime 6691 :=
  lucas_prime _ 2 [2,3,5,223] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h223 (nilP))))) (by decide +kernel)

private theorem h479 : Nat.Prime 479 := trial_prime (by decide +kernel)
private theorem h4523 : Nat.Prime 4523 := trial_prime (by decide +kernel)
private theorem h108553 : Nat.Prime 108553 :=
  lucas_prime _ 5 [2,2,2,3,4523] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h4523 (nilP)))))) (by decide +kernel)

private theorem h1039937741 : Nat.Prime 1039937741 :=
  lucas_prime _ 7 [2,2,5,479,108553] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h479 (consP h108553 (nilP)))))) (by decide +kernel)

private theorem h13916446850063 : Nat.Prime 13916446850063 :=
  lucas_prime _ 5 [2,6691,1039937741] (by decide) (by decide)
    (consP h2 (consP h6691 (consP h1039937741 (nilP)))) (by decide +kernel)

private theorem h2411 : Nat.Prime 2411 := trial_prime (by decide +kernel)
private theorem h21211979 : Nat.Prime 21211979 :=
  lucas_prime _ 2 [2,53,83,2411] (by decide) (by decide)
    (consP h2 (consP h53 (consP h83 (consP h2411 (nilP))))) (by decide +kernel)

private theorem h49169367323 : Nat.Prime 49169367323 :=
  lucas_prime _ 2 [2,19,61,21211979] (by decide) (by decide)
    (consP h2 (consP h19 (consP h61 (consP h21211979 (nilP))))) (by decide +kernel)

private theorem h20310913603 : Nat.Prime 20310913603 :=
  lucas_prime _ 3 [2,3,3,7,131,439,2803] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h7 (consP h131 (consP h439 (consP h2803 (nilP)))))))) (by decide +kernel)

private theorem h10480431419149 : Nat.Prime 10480431419149 :=
  lucas_prime _ 6 [2,2,3,43,20310913603] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h43 (consP h20310913603 (nilP)))))) (by decide +kernel)

private theorem h131489 : Nat.Prime 131489 :=
  lucas_prime _ 3 [2,2,2,2,2,7,587] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h7 (consP h587 (nilP)))))))) (by decide +kernel)

private theorem h3809762287 : Nat.Prime 3809762287 :=
  lucas_prime _ 3 [2,3,11,439,131489] (by decide) (by decide)
    (consP h2 (consP h3 (consP h11 (consP h439 (consP h131489 (nilP)))))) (by decide +kernel)

private theorem h662898637939 : Nat.Prime 662898637939 :=
  lucas_prime _ 2 [2,3,29,3809762287] (by decide) (by decide)
    (consP h2 (consP h3 (consP h29 (consP h3809762287 (nilP))))) (by decide +kernel)

private theorem h1579 : Nat.Prime 1579 := trial_prime (by decide +kernel)
private theorem h148312313 : Nat.Prime 148312313 :=
  lucas_prime _ 3 [2,2,2,59,199,1579] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h59 (consP h199 (consP h1579 (nilP))))))) (by decide +kernel)

private theorem h2567286138031 : Nat.Prime 2567286138031 :=
  lucas_prime _ 6 [2,3,5,577,148312313] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h577 (consP h148312313 (nilP)))))) (by decide +kernel)

private theorem h5659 : Nat.Prime 5659 :=
  lucas_prime _ 2 [2,3,23,41] (by decide) (by decide)
    (consP h2 (consP h3 (consP h23 (consP h41 (nilP))))) (by decide +kernel)

private theorem h107 : Nat.Prime 107 := trial_prime (by decide +kernel)
private theorem h1321451 : Nat.Prime 1321451 :=
  lucas_prime _ 2 [2,5,5,13,19,107] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h13 (consP h19 (consP h107 (nilP))))))) (by decide +kernel)

private theorem h81929963 : Nat.Prime 81929963 :=
  lucas_prime _ 2 [2,31,1321451] (by decide) (by decide)
    (consP h2 (consP h31 (consP h1321451 (nilP)))) (by decide +kernel)

private theorem h6490983248639 : Nat.Prime 6490983248639 :=
  lucas_prime _ 7 [2,7,5659,81929963] (by decide) (by decide)
    (consP h2 (consP h7 (consP h5659 (consP h81929963 (nilP))))) (by decide +kernel)

private theorem h17863 : Nat.Prime 17863 :=
  lucas_prime _ 6 [2,3,13,229] (by decide) (by decide)
    (consP h2 (consP h3 (consP h13 (consP h229 (nilP))))) (by decide +kernel)

private theorem h710053 : Nat.Prime 710053 :=
  lucas_prime _ 18 [2,2,3,7,79,107] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h79 (consP h107 (nilP))))))) (by decide +kernel)

private theorem h357866713 : Nat.Prime 357866713 :=
  lucas_prime _ 10 [2,2,2,3,3,7,710053] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h7 (consP h710053 (nilP)))))))) (by decide +kernel)

private theorem h25570292377277 : Nat.Prime 25570292377277 :=
  lucas_prime _ 2 [2,2,17863,357866713] (by decide) (by decide)
    (consP h2 (consP h2 (consP h17863 (consP h357866713 (nilP))))) (by decide +kernel)

private theorem h5171 : Nat.Prime 5171 :=
  lucas_prime _ 2 [2,5,11,47] (by decide) (by decide)
    (consP h2 (consP h5 (consP h11 (consP h47 (nilP))))) (by decide +kernel)

private theorem h383 : Nat.Prime 383 := trial_prime (by decide +kernel)
private theorem h6538577 : Nat.Prime 6538577 :=
  lucas_prime _ 3 [2,2,2,2,11,97,383] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h11 (consP h97 (consP h383 (nilP)))))))) (by decide +kernel)

private theorem h135243926669 : Nat.Prime 135243926669 :=
  lucas_prime _ 2 [2,2,5171,6538577] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5171 (consP h6538577 (nilP))))) (by decide +kernel)

private theorem h401 : Nat.Prime 401 := trial_prime (by decide +kernel)
private theorem h499 : Nat.Prime 499 := trial_prime (by decide +kernel)
private theorem h400199 : Nat.Prime 400199 :=
  lucas_prime _ 7 [2,401,499] (by decide) (by decide)
    (consP h2 (consP h401 (consP h499 (nilP)))) (by decide +kernel)

private theorem h800399 : Nat.Prime 800399 :=
  lucas_prime _ 13 [2,400199] (by decide) (by decide)
    (consP h2 (consP h400199 (nilP))) (by decide +kernel)

private theorem h20747 : Nat.Prime 20747 :=
  lucas_prime _ 5 [2,11,23,41] (by decide) (by decide)
    (consP h2 (consP h11 (consP h23 (consP h41 (nilP))))) (by decide +kernel)

private theorem h912869 : Nat.Prime 912869 :=
  lucas_prime _ 2 [2,2,11,20747] (by decide) (by decide)
    (consP h2 (consP h2 (consP h11 (consP h20747 (nilP))))) (by decide +kernel)

private theorem h1825739 : Nat.Prime 1825739 :=
  lucas_prime _ 2 [2,912869] (by decide) (by decide)
    (consP h2 (consP h912869 (nilP))) (by decide +kernel)

private theorem h8767918019167 : Nat.Prime 8767918019167 :=
  lucas_prime _ 3 [2,3,800399,1825739] (by decide) (by decide)
    (consP h2 (consP h3 (consP h800399 (consP h1825739 (nilP))))) (by decide +kernel)

private theorem h9923 : Nat.Prime 9923 :=
  lucas_prime _ 2 [2,11,11,41] (by decide) (by decide)
    (consP h2 (consP h11 (consP h11 (consP h41 (nilP))))) (by decide +kernel)

private theorem h1547989 : Nat.Prime 1547989 :=
  lucas_prime _ 2 [2,2,3,13,9923] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h13 (consP h9923 (nilP)))))) (by decide +kernel)

private theorem h204334549 : Nat.Prime 204334549 :=
  lucas_prime _ 7 [2,2,3,11,1547989] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h11 (consP h1547989 (nilP)))))) (by decide +kernel)

private theorem h165102315593 : Nat.Prime 165102315593 :=
  lucas_prime _ 3 [2,2,2,101,204334549] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h101 (consP h204334549 (nilP)))))) (by decide +kernel)

private theorem h311 : Nat.Prime 311 := trial_prime (by decide +kernel)
private theorem h3623 : Nat.Prime 3623 := trial_prime (by decide +kernel)
private theorem h7247 : Nat.Prime 7247 :=
  lucas_prime _ 5 [2,3623] (by decide) (by decide)
    (consP h2 (consP h3623 (nilP))) (by decide +kernel)

private theorem h4609093 : Nat.Prime 4609093 :=
  lucas_prime _ 5 [2,2,3,53,7247] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h53 (consP h7247 (nilP)))))) (by decide +kernel)

private theorem h2931383149 : Nat.Prime 2931383149 :=
  lucas_prime _ 2 [2,2,3,53,4609093] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h53 (consP h4609093 (nilP)))))) (by decide +kernel)

private theorem h1823320318679 : Nat.Prime 1823320318679 :=
  lucas_prime _ 13 [2,311,2931383149] (by decide) (by decide)
    (consP h2 (consP h311 (consP h2931383149 (nilP)))) (by decide +kernel)

private theorem h3391 : Nat.Prime 3391 := trial_prime (by decide +kernel)
private theorem h5779 : Nat.Prime 5779 :=
  lucas_prime _ 2 [2,3,3,3,107] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h107 (nilP)))))) (by decide +kernel)

private theorem h624133 : Nat.Prime 624133 :=
  lucas_prime _ 2 [2,2,3,3,3,5779] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h5779 (nilP))))))) (by decide +kernel)

private theorem h6241331 : Nat.Prime 6241331 :=
  lucas_prime _ 2 [2,5,624133] (by decide) (by decide)
    (consP h2 (consP h5 (consP h624133 (nilP)))) (by decide +kernel)

private theorem h9058343264189 : Nat.Prime 9058343264189 :=
  lucas_prime _ 2 [2,2,107,3391,6241331] (by decide) (by decide)
    (consP h2 (consP h2 (consP h107 (consP h3391 (consP h6241331 (nilP)))))) (by decide +kernel)

private theorem h21001 : Nat.Prime 21001 :=
  lucas_prime _ 11 [2,2,2,3,5,5,5,7] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h5 (consP h5 (consP h7 (nilP))))))))) (by decide +kernel)

private theorem h8820421 : Nat.Prime 8820421 :=
  lucas_prime _ 22 [2,2,3,5,7,21001] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h7 (consP h21001 (nilP))))))) (by decide +kernel)

private theorem h578796026021 : Nat.Prime 578796026021 :=
  lucas_prime _ 2 [2,2,5,17,193,8820421] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h17 (consP h193 (consP h8820421 (nilP))))))) (by decide +kernel)

private theorem h21994248988799 : Nat.Prime 21994248988799 :=
  lucas_prime _ 17 [2,19,578796026021] (by decide) (by decide)
    (consP h2 (consP h19 (consP h578796026021 (nilP)))) (by decide +kernel)

private theorem h1279 : Nat.Prime 1279 := trial_prime (by decide +kernel)
private theorem h208576763 : Nat.Prime 208576763 :=
  lucas_prime _ 2 [2,67,1217,1279] (by decide) (by decide)
    (consP h2 (consP h67 (consP h1217 (consP h1279 (nilP))))) (by decide +kernel)

private theorem h1225597059389 : Nat.Prime 1225597059389 :=
  lucas_prime _ 2 [2,2,13,113,208576763] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h113 (consP h208576763 (nilP)))))) (by decide +kernel)

private theorem h3559 : Nat.Prime 3559 := trial_prime (by decide +kernel)
private theorem h12541 : Nat.Prime 12541 :=
  lucas_prime _ 14 [2,2,3,5,11,19] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h11 (consP h19 (nilP))))))) (by decide +kernel)

private theorem h630848744147 : Nat.Prime 630848744147 :=
  lucas_prime _ 2 [2,37,191,3559,12541] (by decide) (by decide)
    (consP h2 (consP h37 (consP h191 (consP h3559 (consP h12541 (nilP)))))) (by decide +kernel)

private theorem h3181 : Nat.Prime 3181 := trial_prime (by decide +kernel)
private theorem h19087 : Nat.Prime 19087 :=
  lucas_prime _ 19 [2,3,3181] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3181 (nilP)))) (by decide +kernel)

private theorem h4093 : Nat.Prime 4093 := trial_prime (by decide +kernel)
private theorem h19523611 : Nat.Prime 19523611 :=
  lucas_prime _ 2 [2,3,3,5,53,4093] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h5 (consP h53 (consP h4093 (nilP))))))) (by decide +kernel)

private theorem h1490588652629 : Nat.Prime 1490588652629 :=
  lucas_prime _ 2 [2,2,19087,19523611] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19087 (consP h19523611 (nilP))))) (by decide +kernel)

private theorem h2767 : Nat.Prime 2767 := trial_prime (by decide +kernel)
private theorem h3719 : Nat.Prime 3719 := trial_prime (by decide +kernel)
private theorem h4943 : Nat.Prime 4943 := trial_prime (by decide +kernel)
private theorem h6929652492385127 : Nat.Prime 6929652492385127 :=
  lucas_prime _ 5 [2,7,37,263,2767,3719,4943] (by decide) (by decide)
    (consP h2 (consP h7 (consP h37 (consP h263 (consP h2767 (consP h3719 (consP h4943 (nilP)))))))) (by decide +kernel)

private theorem h5281 : Nat.Prime 5281 :=
  lucas_prime _ 7 [2,2,2,2,2,3,5,11] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h11 (nilP))))))))) (by decide +kernel)

private theorem h31687 : Nat.Prime 31687 :=
  lucas_prime _ 3 [2,3,5281] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5281 (nilP)))) (by decide +kernel)

private theorem h4409 : Nat.Prime 4409 := trial_prime (by decide +kernel)
private theorem h26938991 : Nat.Prime 26938991 :=
  lucas_prime _ 7 [2,5,13,47,4409] (by decide) (by decide)
    (consP h2 (consP h5 (consP h13 (consP h47 (consP h4409 (nilP)))))) (by decide +kernel)

private theorem h6828926462537 : Nat.Prime 6828926462537 :=
  lucas_prime _ 3 [2,2,2,31687,26938991] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h31687 (consP h26938991 (nilP)))))) (by decide +kernel)

private theorem h95604970475519 : Nat.Prime 95604970475519 :=
  lucas_prime _ 7 [2,7,6828926462537] (by decide) (by decide)
    (consP h2 (consP h7 (consP h6828926462537 (nilP)))) (by decide +kernel)

private theorem h359 : Nat.Prime 359 := trial_prime (by decide +kernel)
private theorem h947 : Nat.Prime 947 := trial_prime (by decide +kernel)
private theorem h3803 : Nat.Prime 3803 := trial_prime (by decide +kernel)
private theorem h228181 : Nat.Prime 228181 :=
  lucas_prime _ 2 [2,2,3,5,3803] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h3803 (nilP)))))) (by decide +kernel)

private theorem h930904549357 : Nat.Prime 930904549357 :=
  lucas_prime _ 2 [2,2,3,359,947,228181] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h359 (consP h947 (consP h228181 (nilP))))))) (by decide +kernel)

private theorem h6733 : Nat.Prime 6733 :=
  lucas_prime _ 2 [2,2,3,3,11,17] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h11 (consP h17 (nilP))))))) (by decide +kernel)

private theorem h1777513 : Nat.Prime 1777513 :=
  lucas_prime _ 5 [2,2,2,3,11,6733] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h11 (consP h6733 (nilP))))))) (by decide +kernel)

private theorem h81765599 : Nat.Prime 81765599 :=
  lucas_prime _ 11 [2,23,1777513] (by decide) (by decide)
    (consP h2 (consP h23 (consP h1777513 (nilP)))) (by decide +kernel)

private theorem h1611109362697 : Nat.Prime 1611109362697 :=
  lucas_prime _ 5 [2,2,2,3,821,81765599] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h821 (consP h81765599 (nilP))))))) (by decide +kernel)

private theorem h42961 : Nat.Prime 42961 :=
  lucas_prime _ 11 [2,2,2,2,3,5,179] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h179 (nilP)))))))) (by decide +kernel)

private theorem h6703 : Nat.Prime 6703 :=
  lucas_prime _ 5 [2,3,1117] (by decide) (by decide)
    (consP h2 (consP h3 (consP h1117 (nilP)))) (by decide +kernel)

private theorem h2010901 : Nat.Prime 2010901 :=
  lucas_prime _ 6 [2,2,3,5,5,6703] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h5 (consP h6703 (nilP))))))) (by decide +kernel)

private theorem h56305229 : Nat.Prime 56305229 :=
  lucas_prime _ 2 [2,2,7,2010901] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7 (consP h2010901 (nilP))))) (by decide +kernel)

private theorem h4837857886139 : Nat.Prime 4837857886139 :=
  lucas_prime _ 2 [2,42961,56305229] (by decide) (by decide)
    (consP h2 (consP h42961 (consP h56305229 (nilP)))) (by decide +kernel)

private theorem h24677 : Nat.Prime 24677 :=
  lucas_prime _ 2 [2,2,31,199] (by decide) (by decide)
    (consP h2 (consP h2 (consP h31 (consP h199 (nilP))))) (by decide +kernel)

private theorem h195161 : Nat.Prime 195161 :=
  lucas_prime _ 3 [2,2,2,5,7,17,41] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h7 (consP h17 (consP h41 (nilP)))))))) (by decide +kernel)

private theorem h1242524903227 : Nat.Prime 1242524903227 :=
  lucas_prime _ 2 [2,3,43,24677,195161] (by decide) (by decide)
    (consP h2 (consP h3 (consP h43 (consP h24677 (consP h195161 (nilP)))))) (by decide +kernel)

private theorem h509 : Nat.Prime 509 := trial_prime (by decide +kernel)
private theorem h1021 : Nat.Prime 1021 := trial_prime (by decide +kernel)
private theorem h585976371329 : Nat.Prime 585976371329 :=
  lucas_prime _ 3 [2,2,2,2,2,2,2,23,383,509,1021] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h23 (consP h383 (consP h509 (consP h1021 (nilP)))))))))))) (by decide +kernel)

private theorem h1019 : Nat.Prime 1019 := trial_prime (by decide +kernel)
private theorem h2843 : Nat.Prime 2843 := trial_prime (by decide +kernel)
private theorem h500369 : Nat.Prime 500369 :=
  lucas_prime _ 3 [2,2,2,2,11,2843] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h11 (consP h2843 (nilP))))))) (by decide +kernel)

private theorem h20395040441 : Nat.Prime 20395040441 :=
  lucas_prime _ 11 [2,2,2,5,1019,500369] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h1019 (consP h500369 (nilP))))))) (by decide +kernel)

private theorem h12033073860191 : Nat.Prime 12033073860191 :=
  lucas_prime _ 26 [2,5,59,20395040441] (by decide) (by decide)
    (consP h2 (consP h5 (consP h59 (consP h20395040441 (nilP))))) (by decide +kernel)

private theorem h349 : Nat.Prime 349 := trial_prime (by decide +kernel)
private theorem h49559 : Nat.Prime 49559 :=
  lucas_prime _ 11 [2,71,349] (by decide) (by decide)
    (consP h2 (consP h71 (consP h349 (nilP)))) (by decide +kernel)

private theorem h99119 : Nat.Prime 99119 :=
  lucas_prime _ 11 [2,49559] (by decide) (by decide)
    (consP h2 (consP h49559 (nilP))) (by decide +kernel)

private theorem h155009 : Nat.Prime 155009 :=
  lucas_prime _ 3 [2,2,2,2,2,2,2,7,173] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h7 (consP h173 (nilP)))))))))) (by decide +kernel)

private theorem h9925361747867 : Nat.Prime 9925361747867 :=
  lucas_prime _ 2 [2,17,19,99119,155009] (by decide) (by decide)
    (consP h2 (consP h17 (consP h19 (consP h99119 (consP h155009 (nilP)))))) (by decide +kernel)

private theorem h1879 : Nat.Prime 1879 := trial_prime (by decide +kernel)
private theorem h2833 : Nat.Prime 2833 := trial_prime (by decide +kernel)
private theorem h159696211 : Nat.Prime 159696211 :=
  lucas_prime _ 3 [2,3,5,1879,2833] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h1879 (consP h2833 (nilP)))))) (by decide +kernel)

private theorem h1250421332131 : Nat.Prime 1250421332131 :=
  lucas_prime _ 2 [2,3,3,3,5,29,159696211] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h5 (consP h29 (consP h159696211 (nilP)))))))) (by decide +kernel)

private theorem h20006741314097 : Nat.Prime 20006741314097 :=
  lucas_prime _ 3 [2,2,2,2,1250421332131] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h1250421332131 (nilP)))))) (by decide +kernel)

private theorem h977 : Nat.Prime 977 := trial_prime (by decide +kernel)
private theorem h13679 : Nat.Prime 13679 :=
  lucas_prime _ 7 [2,7,977] (by decide) (by decide)
    (consP h2 (consP h7 (consP h977 (nilP)))) (by decide +kernel)

private theorem h52511 : Nat.Prime 52511 :=
  lucas_prime _ 7 [2,5,59,89] (by decide) (by decide)
    (consP h2 (consP h5 (consP h59 (consP h89 (nilP))))) (by decide +kernel)

private theorem h105023 : Nat.Prime 105023 :=
  lucas_prime _ 5 [2,52511] (by decide) (by decide)
    (consP h2 (consP h52511 (nilP))) (by decide +kernel)

private theorem h1427989959299 : Nat.Prime 1427989959299 :=
  lucas_prime _ 2 [2,7,71,13679,105023] (by decide) (by decide)
    (consP h2 (consP h7 (consP h71 (consP h13679 (consP h105023 (nilP)))))) (by decide +kernel)

private theorem h60763 : Nat.Prime 60763 :=
  lucas_prime _ 3 [2,3,13,19,41] (by decide) (by decide)
    (consP h2 (consP h3 (consP h13 (consP h19 (consP h41 (nilP)))))) (by decide +kernel)

private theorem h78459737647 : Nat.Prime 78459737647 :=
  lucas_prime _ 3 [2,3,307,701,60763] (by decide) (by decide)
    (consP h2 (consP h3 (consP h307 (consP h701 (consP h60763 (nilP)))))) (by decide +kernel)

private theorem h313838950589 : Nat.Prime 313838950589 :=
  lucas_prime _ 2 [2,2,78459737647] (by decide) (by decide)
    (consP h2 (consP h2 (consP h78459737647 (nilP)))) (by decide +kernel)

private theorem h293 : Nat.Prime 293 := trial_prime (by decide +kernel)
private theorem h65633 : Nat.Prime 65633 :=
  lucas_prime _ 3 [2,2,2,2,2,7,293] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h7 (consP h293 (nilP)))))))) (by decide +kernel)

private theorem h964148771 : Nat.Prime 964148771 :=
  lucas_prime _ 2 [2,5,13,113,65633] (by decide) (by decide)
    (consP h2 (consP h5 (consP h13 (consP h113 (consP h65633 (nilP)))))) (by decide +kernel)

private theorem h1723898002549 : Nat.Prime 1723898002549 :=
  lucas_prime _ 10 [2,2,3,149,964148771] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h149 (consP h964148771 (nilP)))))) (by decide +kernel)

private theorem h615607 : Nat.Prime 615607 :=
  lucas_prime _ 3 [2,3,37,47,59] (by decide) (by decide)
    (consP h2 (consP h3 (consP h37 (consP h47 (consP h59 (nilP)))))) (by decide +kernel)

private theorem h9151 : Nat.Prime 9151 :=
  lucas_prime _ 3 [2,3,5,5,61] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h5 (consP h61 (nilP)))))) (by decide +kernel)

private theorem h1573973 : Nat.Prime 1573973 :=
  lucas_prime _ 2 [2,2,43,9151] (by decide) (by decide)
    (consP h2 (consP h2 (consP h43 (consP h9151 (nilP))))) (by decide +kernel)

private theorem h749211149 : Nat.Prime 749211149 :=
  lucas_prime _ 2 [2,2,7,17,1573973] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7 (consP h17 (consP h1573973 (nilP)))))) (by decide +kernel)

private theorem h922439255604887 : Nat.Prime 922439255604887 :=
  lucas_prime _ 5 [2,615607,749211149] (by decide) (by decide)
    (consP h2 (consP h615607 (consP h749211149 (nilP)))) (by decide +kernel)

private theorem h991 : Nat.Prime 991 := trial_prime (by decide +kernel)
private theorem h4441 : Nat.Prime 4441 := trial_prime (by decide +kernel)
private theorem h44010311 : Nat.Prime 44010311 :=
  lucas_prime _ 7 [2,5,991,4441] (by decide) (by decide)
    (consP h2 (consP h5 (consP h991 (consP h4441 (nilP))))) (by decide +kernel)

private theorem h32015124695707 : Nat.Prime 32015124695707 :=
  lucas_prime _ 3 [2,3,31,3911,44010311] (by decide) (by decide)
    (consP h2 (consP h3 (consP h31 (consP h3911 (consP h44010311 (nilP)))))) (by decide +kernel)

private theorem h6163 : Nat.Prime 6163 :=
  lucas_prime _ 3 [2,3,13,79] (by decide) (by decide)
    (consP h2 (consP h3 (consP h13 (consP h79 (nilP))))) (by decide +kernel)

private theorem h320477 : Nat.Prime 320477 :=
  lucas_prime _ 2 [2,2,13,6163] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h6163 (nilP))))) (by decide +kernel)

private theorem h96974417339 : Nat.Prime 96974417339 :=
  lucas_prime _ 2 [2,19,7963,320477] (by decide) (by decide)
    (consP h2 (consP h19 (consP h7963 (consP h320477 (nilP))))) (by decide +kernel)

private theorem h175717644218269 : Nat.Prime 175717644218269 :=
  lucas_prime _ 2 [2,2,3,151,96974417339] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h151 (consP h96974417339 (nilP)))))) (by decide +kernel)

private theorem h1459 : Nat.Prime 1459 := trial_prime (by decide +kernel)
private theorem h137147 : Nat.Prime 137147 :=
  lucas_prime _ 2 [2,47,1459] (by decide) (by decide)
    (consP h2 (consP h47 (consP h1459 (nilP)))) (by decide +kernel)

private theorem h500877850229 : Nat.Prime 500877850229 :=
  lucas_prime _ 10 [2,2,7,23,53,107,137147] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7 (consP h23 (consP h53 (consP h107 (consP h137147 (nilP)))))))) (by decide +kernel)

private theorem h2791 : Nat.Prime 2791 := trial_prime (by decide +kernel)
private theorem h16699 : Nat.Prime 16699 :=
  lucas_prime _ 3 [2,3,11,11,23] (by decide) (by decide)
    (consP h2 (consP h3 (consP h11 (consP h11 (consP h23 (nilP)))))) (by decide +kernel)

private theorem h300583 : Nat.Prime 300583 :=
  lucas_prime _ 17 [2,3,3,16699] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h16699 (nilP))))) (by decide +kernel)

private theorem h4134819749 : Nat.Prime 4134819749 :=
  lucas_prime _ 2 [2,2,19,181,300583] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h181 (consP h300583 (nilP)))))) (by decide +kernel)

private theorem h23080563838919 : Nat.Prime 23080563838919 :=
  lucas_prime _ 11 [2,2791,4134819749] (by decide) (by decide)
    (consP h2 (consP h2791 (consP h4134819749 (nilP)))) (by decide +kernel)

private theorem h659 : Nat.Prime 659 := trial_prime (by decide +kernel)
private theorem h1871 : Nat.Prime 1871 := trial_prime (by decide +kernel)
private theorem h86309231 : Nat.Prime 86309231 :=
  lucas_prime _ 7 [2,5,7,659,1871] (by decide) (by decide)
    (consP h2 (consP h5 (consP h7 (consP h659 (consP h1871 (nilP)))))) (by decide +kernel)

private theorem h81373896552959 : Nat.Prime 81373896552959 :=
  lucas_prime _ 19 [2,19,43,577,86309231] (by decide) (by decide)
    (consP h2 (consP h19 (consP h43 (consP h577 (consP h86309231 (nilP)))))) (by decide +kernel)

private theorem h5591 : Nat.Prime 5591 :=
  lucas_prime _ 11 [2,5,13,43] (by decide) (by decide)
    (consP h2 (consP h5 (consP h13 (consP h43 (nilP))))) (by decide +kernel)

private theorem h44729 : Nat.Prime 44729 :=
  lucas_prime _ 3 [2,2,2,5591] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5591 (nilP))))) (by decide +kernel)

private theorem h626207 : Nat.Prime 626207 :=
  lucas_prime _ 5 [2,7,44729] (by decide) (by decide)
    (consP h2 (consP h7 (consP h44729 (nilP)))) (by decide +kernel)

private theorem h37572421 : Nat.Prime 37572421 :=
  lucas_prime _ 6 [2,2,3,5,626207] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h626207 (nilP)))))) (by decide +kernel)

private theorem h225434527 : Nat.Prime 225434527 :=
  lucas_prime _ 3 [2,3,37572421] (by decide) (by decide)
    (consP h2 (consP h3 (consP h37572421 (nilP)))) (by decide +kernel)

private theorem h1352607163 : Nat.Prime 1352607163 :=
  lucas_prime _ 3 [2,3,225434527] (by decide) (by decide)
    (consP h2 (consP h3 (consP h225434527 (nilP)))) (by decide +kernel)

private theorem h670893152849 : Nat.Prime 670893152849 :=
  lucas_prime _ 3 [2,2,2,2,31,1352607163] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h31 (consP h1352607163 (nilP))))))) (by decide +kernel)

private theorem h33544657642451 : Nat.Prime 33544657642451 :=
  lucas_prime _ 2 [2,5,5,670893152849] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h670893152849 (nilP))))) (by decide +kernel)

private theorem h2683572611396081 : Nat.Prime 2683572611396081 :=
  lucas_prime _ 3 [2,2,2,2,5,33544657642451] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h33544657642451 (nilP))))))) (by decide +kernel)

private theorem h69772887896298107 : Nat.Prime 69772887896298107 :=
  lucas_prime _ 5 [2,13,2683572611396081] (by decide) (by decide)
    (consP h2 (consP h13 (consP h2683572611396081 (nilP)))) (by decide +kernel)

private theorem h38237 : Nat.Prime 38237 :=
  lucas_prime _ 2 [2,2,11,11,79] (by decide) (by decide)
    (consP h2 (consP h2 (consP h11 (consP h11 (consP h79 (nilP)))))) (by decide +kernel)

private theorem h4722269501 : Nat.Prime 4722269501 :=
  lucas_prime _ 2 [2,2,5,5,5,13,19,38237] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h5 (consP h5 (consP h13 (consP h19 (consP h38237 (nilP))))))))) (by decide +kernel)

private theorem h7971190917689 : Nat.Prime 7971190917689 :=
  lucas_prime _ 3 [2,2,2,211,4722269501] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h211 (consP h4722269501 (nilP)))))) (by decide +kernel)

private theorem h1493 : Nat.Prime 1493 := trial_prime (by decide +kernel)
private theorem h1559 : Nat.Prime 1559 := trial_prime (by decide +kernel)
private theorem h31181 : Nat.Prime 31181 :=
  lucas_prime _ 2 [2,2,5,1559] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h1559 (nilP))))) (by decide +kernel)

private theorem h61157261511499 : Nat.Prime 61157261511499 :=
  lucas_prime _ 2 [2,3,373,587,1493,31181] (by decide) (by decide)
    (consP h2 (consP h3 (consP h373 (consP h587 (consP h1493 (consP h31181 (nilP))))))) (by decide +kernel)

private theorem h467 : Nat.Prime 467 := trial_prime (by decide +kernel)
private theorem h25219 : Nat.Prime 25219 :=
  lucas_prime _ 2 [2,3,3,3,467] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h467 (nilP)))))) (by decide +kernel)

private theorem h10729 : Nat.Prime 10729 :=
  lucas_prime _ 7 [2,2,2,3,3,149] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h149 (nilP))))))) (by decide +kernel)

private theorem h128749 : Nat.Prime 128749 :=
  lucas_prime _ 2 [2,2,3,10729] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h10729 (nilP))))) (by decide +kernel)

private theorem h201042856397459 : Nat.Prime 201042856397459 :=
  lucas_prime _ 2 [2,83,373,25219,128749] (by decide) (by decide)
    (consP h2 (consP h83 (consP h373 (consP h25219 (consP h128749 (nilP)))))) (by decide +kernel)

private theorem h271 : Nat.Prime 271 := trial_prime (by decide +kernel)
private theorem h44987 : Nat.Prime 44987 :=
  lucas_prime _ 2 [2,83,271] (by decide) (by decide)
    (consP h2 (consP h83 (consP h271 (nilP)))) (by decide +kernel)

private theorem h504607 : Nat.Prime 504607 :=
  lucas_prime _ 3 [2,3,37,2273] (by decide) (by decide)
    (consP h2 (consP h3 (consP h37 (consP h2273 (nilP))))) (by decide +kernel)

private theorem h953431714579 : Nat.Prime 953431714579 :=
  lucas_prime _ 2 [2,3,7,44987,504607] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h44987 (consP h504607 (nilP)))))) (by decide +kernel)

private theorem h1567 : Nat.Prime 1567 := trial_prime (by decide +kernel)
private theorem h35401 : Nat.Prime 35401 :=
  lucas_prime _ 13 [2,2,2,3,5,5,59] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h5 (consP h59 (nilP)))))))) (by decide +kernel)

private theorem h157 : Nat.Prime 157 := trial_prime (by decide +kernel)
private theorem h3319 : Nat.Prime 3319 := trial_prime (by decide +kernel)
private theorem h11463827 : Nat.Prime 11463827 :=
  lucas_prime _ 2 [2,11,157,3319] (by decide) (by decide)
    (consP h2 (consP h11 (consP h157 (consP h3319 (nilP))))) (by decide +kernel)

private theorem h1271874164791019 : Nat.Prime 1271874164791019 :=
  lucas_prime _ 2 [2,1567,35401,11463827] (by decide) (by decide)
    (consP h2 (consP h1567 (consP h35401 (consP h11463827 (nilP))))) (by decide +kernel)

private theorem h2543748329582039 : Nat.Prime 2543748329582039 :=
  lucas_prime _ 13 [2,1271874164791019] (by decide) (by decide)
    (consP h2 (consP h1271874164791019 (nilP))) (by decide +kernel)

private theorem h9161 : Nat.Prime 9161 :=
  lucas_prime _ 3 [2,2,2,5,229] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h229 (nilP)))))) (by decide +kernel)

private theorem h421 : Nat.Prime 421 := trial_prime (by decide +kernel)
private theorem h1303417 : Nat.Prime 1303417 :=
  lucas_prime _ 5 [2,2,2,3,3,43,421] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h43 (consP h421 (nilP)))))))) (by decide +kernel)

private theorem h625640161 : Nat.Prime 625640161 :=
  lucas_prime _ 7 [2,2,2,2,2,3,5,1303417] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h1303417 (nilP))))))))) (by decide +kernel)

private theorem h905575343357519 : Nat.Prime 905575343357519 :=
  lucas_prime _ 7 [2,79,9161,625640161] (by decide) (by decide)
    (consP h2 (consP h79 (consP h9161 (consP h625640161 (nilP))))) (by decide +kernel)

private theorem h641 : Nat.Prime 641 := trial_prime (by decide +kernel)
private theorem h138373 : Nat.Prime 138373 :=
  lucas_prime _ 2 [2,2,3,13,887] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h13 (consP h887 (nilP)))))) (by decide +kernel)

private theorem h9962857 : Nat.Prime 9962857 :=
  lucas_prime _ 5 [2,2,2,3,3,138373] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h138373 (nilP))))))) (by decide +kernel)

private theorem h298885711 : Nat.Prime 298885711 :=
  lucas_prime _ 3 [2,3,5,9962857] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h9962857 (nilP))))) (by decide +kernel)

private theorem h18775402593599 : Nat.Prime 18775402593599 :=
  lucas_prime _ 7 [2,7,7,641,298885711] (by decide) (by decide)
    (consP h2 (consP h7 (consP h7 (consP h641 (consP h298885711 (nilP)))))) (by decide +kernel)

private theorem h389 : Nat.Prime 389 := trial_prime (by decide +kernel)
private theorem h1534217 : Nat.Prime 1534217 :=
  lucas_prime _ 3 [2,2,2,17,29,389] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h17 (consP h29 (consP h389 (nilP))))))) (by decide +kernel)

private theorem h9205303 : Nat.Prime 9205303 :=
  lucas_prime _ 3 [2,3,1534217] (by decide) (by decide)
    (consP h2 (consP h3 (consP h1534217 (nilP)))) (by decide +kernel)

private theorem h80583222463 : Nat.Prime 80583222463 :=
  lucas_prime _ 6 [2,3,1459,9205303] (by decide) (by decide)
    (consP h2 (consP h3 (consP h1459 (consP h9205303 (nilP))))) (by decide +kernel)

private theorem h2739829563743 : Nat.Prime 2739829563743 :=
  lucas_prime _ 5 [2,17,80583222463] (by decide) (by decide)
    (consP h2 (consP h17 (consP h80583222463 (nilP)))) (by decide +kernel)

private theorem h5153 : Nat.Prime 5153 :=
  lucas_prime _ 5 [2,2,2,2,2,7,23] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h7 (consP h23 (nilP)))))))) (by decide +kernel)

private theorem h115419059414273 : Nat.Prime 115419059414273 :=
  lucas_prime _ 3 [2,2,2,2,2,2,2,2,313,443,631,5153] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h313 (consP h443 (consP h631 (consP h5153 (nilP))))))))))))) (by decide +kernel)

private theorem h449 : Nat.Prime 449 := trial_prime (by decide +kernel)
private theorem h643 : Nat.Prime 643 := trial_prime (by decide +kernel)
private theorem h48869 : Nat.Prime 48869 :=
  lucas_prime _ 2 [2,2,19,643] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h643 (nilP))))) (by decide +kernel)

private theorem h684752429 : Nat.Prime 684752429 :=
  lucas_prime _ 2 [2,2,31,113,48869] (by decide) (by decide)
    (consP h2 (consP h2 (consP h31 (consP h113 (consP h48869 (nilP)))))) (by decide +kernel)

private theorem h4919261449937 : Nat.Prime 4919261449937 :=
  lucas_prime _ 3 [2,2,2,2,449,684752429] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h449 (consP h684752429 (nilP))))))) (by decide +kernel)

private theorem h284701 : Nat.Prime 284701 :=
  lucas_prime _ 2 [2,2,3,5,5,13,73] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h5 (consP h13 (consP h73 (nilP)))))))) (by decide +kernel)

private theorem h1312319 : Nat.Prime 1312319 :=
  lucas_prime _ 13 [2,7,7,7,1913] (by decide) (by decide)
    (consP h2 (consP h7 (consP h7 (consP h7 (consP h1913 (nilP)))))) (by decide +kernel)

private theorem h2624639 : Nat.Prime 2624639 :=
  lucas_prime _ 19 [2,1312319] (by decide) (by decide)
    (consP h2 (consP h1312319 (nilP))) (by decide +kernel)

private theorem h8966848175269 : Nat.Prime 8966848175269 :=
  lucas_prime _ 6 [2,2,3,284701,2624639] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h284701 (consP h2624639 (nilP)))))) (by decide +kernel)

private theorem h13297 : Nat.Prime 13297 :=
  lucas_prime _ 5 [2,2,2,2,3,277] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h277 (nilP))))))) (by decide +kernel)

private theorem h57041 : Nat.Prime 57041 :=
  lucas_prime _ 11 [2,2,2,2,5,23,31] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h23 (consP h31 (nilP)))))))) (by decide +kernel)

private theorem h114083 : Nat.Prime 114083 :=
  lucas_prime _ 2 [2,57041] (by decide) (by decide)
    (consP h2 (consP h57041 (nilP))) (by decide +kernel)

private theorem h5882777282579 : Nat.Prime 5882777282579 :=
  lucas_prime _ 2 [2,7,277,13297,114083] (by decide) (by decide)
    (consP h2 (consP h7 (consP h277 (consP h13297 (consP h114083 (nilP)))))) (by decide +kernel)

private theorem h328397 : Nat.Prime 328397 :=
  lucas_prime _ 2 [2,2,19,29,149] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h29 (consP h149 (nilP)))))) (by decide +kernel)

private theorem h285705391 : Nat.Prime 285705391 :=
  lucas_prime _ 6 [2,3,5,29,328397] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h29 (consP h328397 (nilP)))))) (by decide +kernel)

private theorem h4287295097347 : Nat.Prime 4287295097347 :=
  lucas_prime _ 2 [2,3,41,61,285705391] (by decide) (by decide)
    (consP h2 (consP h3 (consP h41 (consP h61 (consP h285705391 (nilP)))))) (by decide +kernel)

private theorem h139 : Nat.Prime 139 := trial_prime (by decide +kernel)
private theorem h7229 : Nat.Prime 7229 :=
  lucas_prime _ 2 [2,2,13,139] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h139 (nilP))))) (by decide +kernel)

private theorem h293107 : Nat.Prime 293107 :=
  lucas_prime _ 11 [2,3,11,4441] (by decide) (by decide)
    (consP h2 (consP h3 (consP h11 (consP h4441 (nilP))))) (by decide +kernel)

private theorem h9840034615933 : Nat.Prime 9840034615933 :=
  lucas_prime _ 5 [2,2,3,3,3,43,7229,293107] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h43 (consP h7229 (consP h293107 (nilP))))))))) (by decide +kernel)

private theorem h98400346159331 : Nat.Prime 98400346159331 :=
  lucas_prime _ 2 [2,5,9840034615933] (by decide) (by decide)
    (consP h2 (consP h5 (consP h9840034615933 (nilP)))) (by decide +kernel)

private theorem h10859 : Nat.Prime 10859 :=
  lucas_prime _ 2 [2,61,89] (by decide) (by decide)
    (consP h2 (consP h61 (consP h89 (nilP)))) (by decide +kernel)

private theorem h4647653 : Nat.Prime 4647653 :=
  lucas_prime _ 2 [2,2,107,10859] (by decide) (by decide)
    (consP h2 (consP h2 (consP h107 (consP h10859 (nilP))))) (by decide +kernel)

private theorem h173757155059 : Nat.Prime 173757155059 :=
  lucas_prime _ 2 [2,3,3,31,67,4647653] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h31 (consP h67 (consP h4647653 (nilP))))))) (by decide +kernel)

private theorem h76800662536079 : Nat.Prime 76800662536079 :=
  lucas_prime _ 19 [2,13,17,173757155059] (by decide) (by decide)
    (consP h2 (consP h13 (consP h17 (consP h173757155059 (nilP))))) (by decide +kernel)

private theorem h101287 : Nat.Prime 101287 :=
  lucas_prime _ 3 [2,3,3,17,331] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h17 (consP h331 (nilP)))))) (by decide +kernel)

private theorem h607723 : Nat.Prime 607723 :=
  lucas_prime _ 2 [2,3,101287] (by decide) (by decide)
    (consP h2 (consP h3 (consP h101287 (nilP)))) (by decide +kernel)

private theorem h512918213 : Nat.Prime 512918213 :=
  lucas_prime _ 2 [2,2,211,607723] (by decide) (by decide)
    (consP h2 (consP h2 (consP h211 (consP h607723 (nilP))))) (by decide +kernel)

private theorem h369301113361 : Nat.Prime 369301113361 :=
  lucas_prime _ 7 [2,2,2,2,3,3,5,512918213] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h512918213 (nilP))))))))) (by decide +kernel)

private theorem h13294840080997 : Nat.Prime 13294840080997 :=
  lucas_prime _ 5 [2,2,3,3,369301113361] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h369301113361 (nilP)))))) (by decide +kernel)

private theorem h3509837781383209 : Nat.Prime 3509837781383209 :=
  lucas_prime _ 7 [2,2,2,3,11,13294840080997] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h11 (consP h13294840080997 (nilP))))))) (by decide +kernel)

private theorem h733 : Nat.Prime 733 := trial_prime (by decide +kernel)
private theorem h118747 : Nat.Prime 118747 :=
  lucas_prime _ 2 [2,3,3,3,3,733] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h733 (nilP))))))) (by decide +kernel)

private theorem h55573597 : Nat.Prime 55573597 :=
  lucas_prime _ 5 [2,2,3,3,13,118747] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h13 (consP h118747 (nilP))))))) (by decide +kernel)

private theorem h222294389 : Nat.Prime 222294389 :=
  lucas_prime _ 2 [2,2,55573597] (by decide) (by decide)
    (consP h2 (consP h2 (consP h55573597 (nilP)))) (by decide +kernel)

private theorem h6109094398499 : Nat.Prime 6109094398499 :=
  lucas_prime _ 2 [2,7,13,151,222294389] (by decide) (by decide)
    (consP h2 (consP h7 (consP h13 (consP h151 (consP h222294389 (nilP)))))) (by decide +kernel)

private theorem h661 : Nat.Prime 661 := trial_prime (by decide +kernel)
private theorem h14543 : Nat.Prime 14543 :=
  lucas_prime _ 5 [2,11,661] (by decide) (by decide)
    (consP h2 (consP h11 (consP h661 (nilP)))) (by decide +kernel)

private theorem h126989477 : Nat.Prime 126989477 :=
  lucas_prime _ 2 [2,2,37,59,14543] (by decide) (by decide)
    (consP h2 (consP h2 (consP h37 (consP h59 (consP h14543 (nilP)))))) (by decide +kernel)

private theorem h3047747449 : Nat.Prime 3047747449 :=
  lucas_prime _ 7 [2,2,2,3,126989477] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h126989477 (nilP)))))) (by decide +kernel)

private theorem h16677274040929 : Nat.Prime 16677274040929 :=
  lucas_prime _ 7 [2,2,2,2,2,3,3,19,3047747449] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h19 (consP h3047747449 (nilP)))))))))) (by decide +kernel)

private theorem h3539 : Nat.Prime 3539 := trial_prime (by decide +kernel)
private theorem h7079 : Nat.Prime 7079 :=
  lucas_prime _ 7 [2,3539] (by decide) (by decide)
    (consP h2 (consP h3539 (nilP))) (by decide +kernel)

private theorem h693743 : Nat.Prime 693743 :=
  lucas_prime _ 5 [2,7,7,7079] (by decide) (by decide)
    (consP h2 (consP h7 (consP h7 (consP h7079 (nilP))))) (by decide +kernel)

private theorem h7282804402607 : Nat.Prime 7282804402607 :=
  lucas_prime _ 5 [2,19,227,1217,693743] (by decide) (by decide)
    (consP h2 (consP h19 (consP h227 (consP h1217 (consP h693743 (nilP)))))) (by decide +kernel)

private theorem h1319 : Nat.Prime 1319 := trial_prime (by decide +kernel)
private theorem h36857 : Nat.Prime 36857 :=
  lucas_prime _ 3 [2,2,2,17,271] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h17 (consP h271 (nilP)))))) (by decide +kernel)

private theorem h1990279 : Nat.Prime 1990279 :=
  lucas_prime _ 3 [2,3,3,3,36857] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h36857 (nilP)))))) (by decide +kernel)

private theorem h59153282906501057 : Nat.Prime 59153282906501057 :=
  lucas_prime _ 3 [2,2,2,2,2,2,7,13,53,73,1319,1990279] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h7 (consP h13 (consP h53 (consP h73 (consP h1319 (consP h1990279 (nilP))))))))))))) (by decide +kernel)

private theorem h1553 : Nat.Prime 1553 := trial_prime (by decide +kernel)
private theorem h306661 : Nat.Prime 306661 :=
  lucas_prime _ 2 [2,2,3,5,19,269] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h19 (consP h269 (nilP))))))) (by decide +kernel)

private theorem h16264703291017 : Nat.Prime 16264703291017 :=
  lucas_prime _ 5 [2,2,2,3,1423,1553,306661] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h1423 (consP h1553 (consP h306661 (nilP)))))))) (by decide +kernel)

private theorem h65058813164069 : Nat.Prime 65058813164069 :=
  lucas_prime _ 2 [2,2,16264703291017] (by decide) (by decide)
    (consP h2 (consP h2 (consP h16264703291017 (nilP)))) (by decide +kernel)

private theorem h1249 : Nat.Prime 1249 := trial_prime (by decide +kernel)
private theorem h66731573 : Nat.Prime 66731573 :=
  lucas_prime _ 2 [2,2,19,19,37,1249] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h19 (consP h37 (consP h1249 (nilP))))))) (by decide +kernel)

private theorem h400389439 : Nat.Prime 400389439 :=
  lucas_prime _ 3 [2,3,66731573] (by decide) (by decide)
    (consP h2 (consP h3 (consP h66731573 (nilP)))) (by decide +kernel)

private theorem h264994547086639 : Nat.Prime 264994547086639 :=
  lucas_prime _ 3 [2,3,3,83,443,400389439] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h83 (consP h443 (consP h400389439 (nilP))))))) (by decide +kernel)

private theorem h3457 : Nat.Prime 3457 := trial_prime (by decide +kernel)
private theorem h10765099 : Nat.Prime 10765099 :=
  lucas_prime _ 3 [2,3,3,173,3457] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h173 (consP h3457 (nilP)))))) (by decide +kernel)

private theorem h36131762981621 : Nat.Prime 36131762981621 :=
  lucas_prime _ 2 [2,2,5,283,593,10765099] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h283 (consP h593 (consP h10765099 (nilP))))))) (by decide +kernel)

private theorem h541 : Nat.Prime 541 := trial_prime (by decide +kernel)
private theorem h16231 : Nat.Prime 16231 :=
  lucas_prime _ 3 [2,3,5,541] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h541 (nilP))))) (by decide +kernel)

private theorem h85903 : Nat.Prime 85903 :=
  lucas_prime _ 3 [2,3,103,139] (by decide) (by decide)
    (consP h2 (consP h3 (consP h103 (consP h139 (nilP))))) (by decide +kernel)

private theorem h859031 : Nat.Prime 859031 :=
  lucas_prime _ 37 [2,5,85903] (by decide) (by decide)
    (consP h2 (consP h5 (consP h85903 (nilP)))) (by decide +kernel)

private theorem h123841123454003 : Nat.Prime 123841123454003 :=
  lucas_prime _ 2 [2,4441,16231,859031] (by decide) (by decide)
    (consP h2 (consP h4441 (consP h16231 (consP h859031 (nilP))))) (by decide +kernel)

private theorem h135028514655319 : Nat.Prime 135028514655319 :=
  lucas_prime _ 6 [2,3,17,149,521,2767,6163] (by decide) (by decide)
    (consP h2 (consP h3 (consP h17 (consP h149 (consP h521 (consP h2767 (consP h6163 (nilP)))))))) (by decide +kernel)

private theorem h613 : Nat.Prime 613 := trial_prime (by decide +kernel)
private theorem h1151 : Nat.Prime 1151 := trial_prime (by decide +kernel)
private theorem h9323 : Nat.Prime 9323 :=
  lucas_prime _ 2 [2,59,79] (by decide) (by decide)
    (consP h2 (consP h59 (consP h79 (nilP)))) (by decide +kernel)

private theorem h3318989 : Nat.Prime 3318989 :=
  lucas_prime _ 2 [2,2,89,9323] (by decide) (by decide)
    (consP h2 (consP h2 (consP h89 (consP h9323 (nilP))))) (by decide +kernel)

private theorem h6637979 : Nat.Prime 6637979 :=
  lucas_prime _ 2 [2,3318989] (by decide) (by decide)
    (consP h2 (consP h3318989 (nilP))) (by decide +kernel)

private theorem h46835123771771 : Nat.Prime 46835123771771 :=
  lucas_prime _ 2 [2,5,613,1151,6637979] (by decide) (by decide)
    (consP h2 (consP h5 (consP h613 (consP h1151 (consP h6637979 (nilP)))))) (by decide +kernel)

private theorem h27743 : Nat.Prime 27743 :=
  lucas_prime _ 5 [2,11,13,97] (by decide) (by decide)
    (consP h2 (consP h11 (consP h13 (consP h97 (nilP))))) (by decide +kernel)

private theorem h55487 : Nat.Prime 55487 :=
  lucas_prime _ 5 [2,27743] (by decide) (by decide)
    (consP h2 (consP h27743 (nilP))) (by decide +kernel)

private theorem h1080763 : Nat.Prime 1080763 :=
  lucas_prime _ 2 [2,3,43,59,71] (by decide) (by decide)
    (consP h2 (consP h3 (consP h43 (consP h59 (consP h71 (nilP)))))) (by decide +kernel)

private theorem h36460724321249 : Nat.Prime 36460724321249 :=
  lucas_prime _ 3 [2,2,2,2,2,19,55487,1080763] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h19 (consP h55487 (consP h1080763 (nilP))))))))) (by decide +kernel)

private theorem h857 : Nat.Prime 857 := trial_prime (by decide +kernel)
private theorem h354799 : Nat.Prime 354799 :=
  lucas_prime _ 3 [2,3,3,23,857] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h23 (consP h857 (nilP)))))) (by decide +kernel)

private theorem h4787 : Nat.Prime 4787 := trial_prime (by decide +kernel)
private theorem h13164251 : Nat.Prime 13164251 :=
  lucas_prime _ 6 [2,5,5,5,11,4787] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h5 (consP h11 (consP h4787 (nilP))))))) (by decide +kernel)

private theorem h157971013 : Nat.Prime 157971013 :=
  lucas_prime _ 2 [2,2,3,13164251] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h13164251 (nilP))))) (by decide +kernel)

private theorem h54366518718145391 : Nat.Prime 54366518718145391 :=
  lucas_prime _ 7 [2,5,97,354799,157971013] (by decide) (by decide)
    (consP h2 (consP h5 (consP h97 (consP h354799 (consP h157971013 (nilP)))))) (by decide +kernel)

private theorem h42043 : Nat.Prime 42043 :=
  lucas_prime _ 5 [2,3,7,7,11,13] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h7 (consP h11 (consP h13 (nilP))))))) (by decide +kernel)

private theorem h6239447 : Nat.Prime 6239447 :=
  lucas_prime _ 5 [2,61,199,257] (by decide) (by decide)
    (consP h2 (consP h61 (consP h199 (consP h257 (nilP))))) (by decide +kernel)

private theorem h17313454634587 : Nat.Prime 17313454634587 :=
  lucas_prime _ 2 [2,3,11,42043,6239447] (by decide) (by decide)
    (consP h2 (consP h3 (consP h11 (consP h42043 (consP h6239447 (nilP)))))) (by decide +kernel)

private theorem h4211 : Nat.Prime 4211 := trial_prime (by decide +kernel)
private theorem h134753 : Nat.Prime 134753 :=
  lucas_prime _ 3 [2,2,2,2,2,4211] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h4211 (nilP))))))) (by decide +kernel)

private theorem h19009 : Nat.Prime 19009 :=
  lucas_prime _ 23 [2,2,2,2,2,2,3,3,3,11] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h11 (nilP))))))))))) (by decide +kernel)

private theorem h1102523 : Nat.Prime 1102523 :=
  lucas_prime _ 2 [2,29,19009] (by decide) (by decide)
    (consP h2 (consP h29 (consP h19009 (nilP)))) (by decide +kernel)

private theorem h61741289 : Nat.Prime 61741289 :=
  lucas_prime _ 6 [2,2,2,7,1102523] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h7 (consP h1102523 (nilP)))))) (by decide +kernel)

private theorem h282874013164979 : Nat.Prime 282874013164979 :=
  lucas_prime _ 2 [2,17,134753,61741289] (by decide) (by decide)
    (consP h2 (consP h17 (consP h134753 (consP h61741289 (nilP))))) (by decide +kernel)

private theorem h13177 : Nat.Prime 13177 :=
  lucas_prime _ 5 [2,2,2,3,3,3,61] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h61 (nilP)))))))) (by decide +kernel)

private theorem h16149256829 : Nat.Prime 16149256829 :=
  lucas_prime _ 2 [2,2,17,67,269,13177] (by decide) (by decide)
    (consP h2 (consP h2 (consP h17 (consP h67 (consP h269 (consP h13177 (nilP))))))) (by decide +kernel)

private theorem h790667614347841 : Nat.Prime 790667614347841 :=
  lucas_prime _ 7 [2,2,2,2,2,2,3,3,5,17,16149256829] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h17 (consP h16149256829 (nilP)))))))))))) (by decide +kernel)

private theorem h42641 : Nat.Prime 42641 :=
  lucas_prime _ 3 [2,2,2,2,5,13,41] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h13 (consP h41 (nilP)))))))) (by decide +kernel)

private theorem h1867 : Nat.Prime 1867 := trial_prime (by decide +kernel)
private theorem h119489 : Nat.Prime 119489 :=
  lucas_prime _ 3 [2,2,2,2,2,2,1867] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h1867 (nilP)))))))) (by decide +kernel)

private theorem h2389781 : Nat.Prime 2389781 :=
  lucas_prime _ 2 [2,2,5,119489] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h119489 (nilP))))) (by decide +kernel)

private theorem h78261236444929 : Nat.Prime 78261236444929 :=
  lucas_prime _ 14 [2,2,2,2,2,2,2,2,3,42641,2389781] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h42641 (consP h2389781 (nilP)))))))))))) (by decide +kernel)

private theorem h36901 : Nat.Prime 36901 :=
  lucas_prime _ 2 [2,2,3,3,5,5,41] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h5 (consP h41 (nilP)))))))) (by decide +kernel)

private theorem h36511523155559 : Nat.Prime 36511523155559 :=
  lucas_prime _ 7 [2,11,73,131,4703,36901] (by decide) (by decide)
    (consP h2 (consP h11 (consP h73 (consP h131 (consP h4703 (consP h36901 (nilP))))))) (by decide +kernel)

private theorem h397 : Nat.Prime 397 := trial_prime (by decide +kernel)
private theorem h353 : Nat.Prime 353 := trial_prime (by decide +kernel)
private theorem h1667 : Nat.Prime 1667 := trial_prime (by decide +kernel)
private theorem h5884511 : Nat.Prime 5884511 :=
  lucas_prime _ 17 [2,5,353,1667] (by decide) (by decide)
    (consP h2 (consP h5 (consP h353 (consP h1667 (nilP))))) (by decide +kernel)

private theorem h70084526011 : Nat.Prime 70084526011 :=
  lucas_prime _ 10 [2,3,5,397,5884511] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h397 (consP h5884511 (nilP)))))) (by decide +kernel)

private theorem h26491950832159 : Nat.Prime 26491950832159 :=
  lucas_prime _ 6 [2,3,3,3,7,70084526011] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h7 (consP h70084526011 (nilP))))))) (by decide +kernel)

private theorem h1367 : Nat.Prime 1367 := trial_prime (by decide +kernel)
private theorem h19139 : Nat.Prime 19139 :=
  lucas_prime _ 2 [2,7,1367] (by decide) (by decide)
    (consP h2 (consP h7 (consP h1367 (nilP)))) (by decide +kernel)

private theorem h153113 : Nat.Prime 153113 :=
  lucas_prime _ 3 [2,2,2,19139] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h19139 (nilP))))) (by decide +kernel)

private theorem h3380873 : Nat.Prime 3380873 :=
  lucas_prime _ 3 [2,2,2,11,103,373] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h11 (consP h103 (consP h373 (nilP))))))) (by decide +kernel)

private theorem h554926811399729 : Nat.Prime 554926811399729 :=
  lucas_prime _ 3 [2,2,2,2,67,153113,3380873] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h67 (consP h153113 (consP h3380873 (nilP)))))))) (by decide +kernel)

private theorem h1109853622799459 : Nat.Prime 1109853622799459 :=
  lucas_prime _ 2 [2,554926811399729] (by decide) (by decide)
    (consP h2 (consP h554926811399729 (nilP))) (by decide +kernel)

private theorem h5015013433 : Nat.Prime 5015013433 :=
  lucas_prime _ 5 [2,2,2,3,11,11,13,71,1871] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h11 (consP h11 (consP h13 (consP h71 (consP h1871 (nilP)))))))))) (by decide +kernel)

private theorem h5075193594197 : Nat.Prime 5075193594197 :=
  lucas_prime _ 2 [2,2,11,23,5015013433] (by decide) (by decide)
    (consP h2 (consP h2 (consP h11 (consP h23 (consP h5015013433 (nilP)))))) (by decide +kernel)

private theorem h7683843101614259 : Nat.Prime 7683843101614259 :=
  lucas_prime _ 2 [2,757,5075193594197] (by decide) (by decide)
    (consP h2 (consP h757 (consP h5075193594197 (nilP)))) (by decide +kernel)

private theorem h3691 : Nat.Prime 3691 := trial_prime (by decide +kernel)
private theorem h100247561 : Nat.Prime 100247561 :=
  lucas_prime _ 3 [2,2,2,5,7,97,3691] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h7 (consP h97 (consP h3691 (nilP)))))))) (by decide +kernel)

private theorem h10826736589 : Nat.Prime 10826736589 :=
  lucas_prime _ 13 [2,2,3,3,3,100247561] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h100247561 (nilP))))))) (by decide +kernel)

private theorem h255857439071249 : Nat.Prime 255857439071249 :=
  lucas_prime _ 3 [2,2,2,2,7,211,10826736589] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h7 (consP h211 (consP h10826736589 (nilP)))))))) (by decide +kernel)

private theorem h120917 : Nat.Prime 120917 :=
  lucas_prime _ 2 [2,2,19,37,43] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h37 (consP h43 (nilP)))))) (by decide +kernel)

private theorem h12067511 : Nat.Prime 12067511 :=
  lucas_prime _ 14 [2,5,7,13,89,149] (by decide) (by decide)
    (consP h2 (consP h5 (consP h7 (consP h13 (consP h89 (consP h149 (nilP))))))) (by decide +kernel)

private theorem h1873570720221709 : Nat.Prime 1873570720221709 :=
  lucas_prime _ 7 [2,2,3,107,120917,12067511] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h107 (consP h120917 (consP h12067511 (nilP))))))) (by decide +kernel)

private theorem h7741 : Nat.Prime 7741 :=
  lucas_prime _ 7 [2,2,3,3,5,43] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h43 (nilP))))))) (by decide +kernel)

private theorem h21149 : Nat.Prime 21149 :=
  lucas_prime _ 3 [2,2,17,311] (by decide) (by decide)
    (consP h2 (consP h2 (consP h17 (consP h311 (nilP))))) (by decide +kernel)

private theorem h42299 : Nat.Prime 42299 :=
  lucas_prime _ 2 [2,21149] (by decide) (by decide)
    (consP h2 (consP h21149 (nilP))) (by decide +kernel)

private theorem h507589 : Nat.Prime 507589 :=
  lucas_prime _ 6 [2,2,3,42299] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h42299 (nilP))))) (by decide +kernel)

private theorem h60510395314601 : Nat.Prime 60510395314601 :=
  lucas_prime _ 6 [2,2,2,5,5,7,11,7741,507589] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h5 (consP h7 (consP h11 (consP h7741 (consP h507589 (nilP)))))))))) (by decide +kernel)

private theorem h1303 : Nat.Prime 1303 := trial_prime (by decide +kernel)
private theorem h1004761 : Nat.Prime 1004761 :=
  lucas_prime _ 19 [2,2,2,3,3,5,2791] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h2791 (nilP)))))))) (by decide +kernel)

private theorem h484405325711 : Nat.Prime 484405325711 :=
  lucas_prime _ 13 [2,5,37,1303,1004761] (by decide) (by decide)
    (consP h2 (consP h5 (consP h37 (consP h1303 (consP h1004761 (nilP)))))) (by decide +kernel)

private theorem h657822432315539 : Nat.Prime 657822432315539 :=
  lucas_prime _ 6 [2,7,97,484405325711] (by decide) (by decide)
    (consP h2 (consP h7 (consP h97 (consP h484405325711 (nilP))))) (by decide +kernel)

private theorem h599 : Nat.Prime 599 := trial_prime (by decide +kernel)
private theorem h23029 : Nat.Prime 23029 :=
  lucas_prime _ 2 [2,2,3,19,101] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h19 (consP h101 (nilP)))))) (by decide +kernel)

private theorem h827662261 : Nat.Prime 827662261 :=
  lucas_prime _ 6 [2,2,3,5,599,23029] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h599 (consP h23029 (nilP))))))) (by decide +kernel)

private theorem h4965973567 : Nat.Prime 4965973567 :=
  lucas_prime _ 3 [2,3,827662261] (by decide) (by decide)
    (consP h2 (consP h3 (consP h827662261 (nilP)))) (by decide +kernel)

private theorem h71500087417667 : Nat.Prime 71500087417667 :=
  lucas_prime _ 2 [2,23,313,4965973567] (by decide) (by decide)
    (consP h2 (consP h23 (consP h313 (consP h4965973567 (nilP))))) (by decide +kernel)

private theorem h709 : Nat.Prime 709 := trial_prime (by decide +kernel)
private theorem h97843 : Nat.Prime 97843 :=
  lucas_prime _ 2 [2,3,23,709] (by decide) (by decide)
    (consP h2 (consP h3 (consP h23 (consP h709 (nilP))))) (by decide +kernel)

private theorem h599973277 : Nat.Prime 599973277 :=
  lucas_prime _ 2 [2,2,3,7,73,97843] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h73 (consP h97843 (nilP))))))) (by decide +kernel)

private theorem h12387048276943 : Nat.Prime 12387048276943 :=
  lucas_prime _ 3 [2,3,3,31,37,599973277] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h31 (consP h37 (consP h599973277 (nilP))))))) (by decide +kernel)

private theorem h569804220739379 : Nat.Prime 569804220739379 :=
  lucas_prime _ 2 [2,23,12387048276943] (by decide) (by decide)
    (consP h2 (consP h23 (consP h12387048276943 (nilP)))) (by decide +kernel)

private theorem h3919 : Nat.Prime 3919 := trial_prime (by decide +kernel)
private theorem h10361837 : Nat.Prime 10361837 :=
  lucas_prime _ 2 [2,2,661,3919] (by decide) (by decide)
    (consP h2 (consP h2 (consP h661 (consP h3919 (nilP))))) (by decide +kernel)

private theorem h57197340241 : Nat.Prime 57197340241 :=
  lucas_prime _ 7 [2,2,2,2,3,5,23,10361837] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h23 (consP h10361837 (nilP))))))))) (by decide +kernel)

private theorem h28141091398573 : Nat.Prime 28141091398573 :=
  lucas_prime _ 5 [2,2,3,41,57197340241] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h41 (consP h57197340241 (nilP)))))) (by decide +kernel)

private theorem h569 : Nat.Prime 569 := trial_prime (by decide +kernel)
private theorem h10243 : Nat.Prime 10243 :=
  lucas_prime _ 7 [2,3,3,569] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h569 (nilP))))) (by decide +kernel)

private theorem h860413 : Nat.Prime 860413 :=
  lucas_prime _ 2 [2,2,3,7,10243] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h10243 (nilP)))))) (by decide +kernel)

private theorem h3441653 : Nat.Prime 3441653 :=
  lucas_prime _ 2 [2,2,860413] (by decide) (by decide)
    (consP h2 (consP h2 (consP h860413 (nilP)))) (by decide +kernel)

private theorem h6883307 : Nat.Prime 6883307 :=
  lucas_prime _ 2 [2,3441653] (by decide) (by decide)
    (consP h2 (consP h3441653 (nilP))) (by decide +kernel)

private theorem h2141 : Nat.Prime 2141 := trial_prime (by decide +kernel)
private theorem h313510913 : Nat.Prime 313510913 :=
  lucas_prime _ 3 [2,2,2,2,2,2,2,2,2,2,11,13,2141] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h11 (consP h13 (consP h2141 (nilP)))))))))))))) (by decide +kernel)

private theorem h627021827 : Nat.Prime 627021827 :=
  lucas_prime _ 2 [2,313510913] (by decide) (by decide)
    (consP h2 (consP h313510913 (nilP))) (by decide +kernel)

private theorem h146743446852024227 : Nat.Prime 146743446852024227 :=
  lucas_prime _ 2 [2,17,6883307,627021827] (by decide) (by decide)
    (consP h2 (consP h17 (consP h6883307 (consP h627021827 (nilP))))) (by decide +kernel)

private theorem h4591602451999838062831 : Nat.Prime 4591602451999838062831 :=
  lucas_prime _ 12 [2,3,5,7,149,146743446852024227] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h7 (consP h149 (consP h146743446852024227 (nilP))))))) (by decide +kernel)

private theorem h1039 : Nat.Prime 1039 := trial_prime (by decide +kernel)
private theorem h31393 : Nat.Prime 31393 :=
  lucas_prime _ 5 [2,2,2,2,2,3,3,109] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h109 (nilP))))))))) (by decide +kernel)

private theorem h3467 : Nat.Prime 3467 := trial_prime (by decide +kernel)
private theorem h69341 : Nat.Prime 69341 :=
  lucas_prime _ 3 [2,2,5,3467] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h3467 (nilP))))) (by decide +kernel)

private theorem h4353644027 : Nat.Prime 4353644027 :=
  lucas_prime _ 2 [2,31393,69341] (by decide) (by decide)
    (consP h2 (consP h31393 (consP h69341 (nilP)))) (by decide +kernel)

private theorem h12783230543093779 : Nat.Prime 12783230543093779 :=
  lucas_prime _ 3 [2,3,3,157,1039,4353644027] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h157 (consP h1039 (consP h4353644027 (nilP))))))) (by decide +kernel)

private theorem h2801 : Nat.Prime 2801 := trial_prime (by decide +kernel)
private theorem h9319 : Nat.Prime 9319 :=
  lucas_prime _ 3 [2,3,1553] (by decide) (by decide)
    (consP h2 (consP h3 (consP h1553 (nilP)))) (by decide +kernel)

private theorem h2019156441867151 : Nat.Prime 2019156441867151 :=
  lucas_prime _ 11 [2,3,5,5,43,67,179,2801,9319] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h5 (consP h43 (consP h67 (consP h179 (consP h2801 (consP h9319 (nilP)))))))))) (by decide +kernel)

private theorem h8941 : Nat.Prime 8941 :=
  lucas_prime _ 6 [2,2,3,5,149] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h149 (nilP)))))) (by decide +kernel)

private theorem h5829533 : Nat.Prime 5829533 :=
  lucas_prime _ 2 [2,2,163,8941] (by decide) (by decide)
    (consP h2 (consP h2 (consP h163 (consP h8941 (nilP))))) (by decide +kernel)

private theorem h34977199 : Nat.Prime 34977199 :=
  lucas_prime _ 3 [2,3,5829533] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5829533 (nilP)))) (by decide +kernel)

private theorem h9583752527 : Nat.Prime 9583752527 :=
  lucas_prime _ 5 [2,137,34977199] (by decide) (by decide)
    (consP h2 (consP h137 (consP h34977199 (nilP)))) (by decide +kernel)

private theorem h195738561611449 : Nat.Prime 195738561611449 :=
  lucas_prime _ 7 [2,2,2,3,23,37,9583752527] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h23 (consP h37 (consP h9583752527 (nilP)))))))) (by decide +kernel)

private theorem h5273 : Nat.Prime 5273 :=
  lucas_prime _ 3 [2,2,2,659] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h659 (nilP))))) (by decide +kernel)

private theorem h73823 : Nat.Prime 73823 :=
  lucas_prime _ 5 [2,7,5273] (by decide) (by decide)
    (consP h2 (consP h7 (consP h5273 (nilP)))) (by decide +kernel)

private theorem h7684711 : Nat.Prime 7684711 :=
  lucas_prime _ 3 [2,3,5,11,11,29,73] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h11 (consP h11 (consP h29 (consP h73 (nilP)))))))) (by decide +kernel)

private theorem h467462138206073 : Nat.Prime 467462138206073 :=
  lucas_prime _ 3 [2,2,2,103,73823,7684711] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h103 (consP h73823 (consP h7684711 (nilP))))))) (by decide +kernel)

private theorem h1787 : Nat.Prime 1787 := trial_prime (by decide +kernel)
private theorem h225079 : Nat.Prime 225079 :=
  lucas_prime _ 3 [2,3,7,23,233] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h23 (consP h233 (nilP)))))) (by decide +kernel)

private theorem h2909 : Nat.Prime 2909 := trial_prime (by decide +kernel)
private theorem h2554103 : Nat.Prime 2554103 :=
  lucas_prime _ 5 [2,439,2909] (by decide) (by decide)
    (consP h2 (consP h439 (consP h2909 (nilP)))) (by decide +kernel)

private theorem h22600633750372019 : Nat.Prime 22600633750372019 :=
  lucas_prime _ 6 [2,11,1787,225079,2554103] (by decide) (by decide)
    (consP h2 (consP h11 (consP h1787 (consP h225079 (consP h2554103 (nilP)))))) (by decide +kernel)

private theorem h673 : Nat.Prime 673 := trial_prime (by decide +kernel)
private theorem h14924449 : Nat.Prime 14924449 :=
  lucas_prime _ 13 [2,2,2,2,2,3,3,7,11,673] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h7 (consP h11 (consP h673 (nilP))))))))))) (by decide +kernel)

private theorem h17467 : Nat.Prime 17467 :=
  lucas_prime _ 3 [2,3,41,71] (by decide) (by decide)
    (consP h2 (consP h3 (consP h41 (consP h71 (nilP))))) (by decide +kernel)

private theorem h314407 : Nat.Prime 314407 :=
  lucas_prime _ 13 [2,3,3,17467] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h17467 (nilP))))) (by decide +kernel)

private theorem h50305121 : Nat.Prime 50305121 :=
  lucas_prime _ 6 [2,2,2,2,2,5,314407] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h314407 (nilP)))))))) (by decide +kernel)

private theorem h1501552425606659 : Nat.Prime 1501552425606659 :=
  lucas_prime _ 2 [2,14924449,50305121] (by decide) (by decide)
    (consP h2 (consP h14924449 (consP h50305121 (nilP)))) (by decide +kernel)

private theorem h11779 : Nat.Prime 11779 :=
  lucas_prime _ 2 [2,3,13,151] (by decide) (by decide)
    (consP h2 (consP h3 (consP h13 (consP h151 (nilP))))) (by decide +kernel)

private theorem h99571 : Nat.Prime 99571 :=
  lucas_prime _ 2 [2,3,5,3319] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h3319 (nilP))))) (by decide +kernel)

private theorem h380133724958609 : Nat.Prime 380133724958609 :=
  lucas_prime _ 3 [2,2,2,2,47,431,11779,99571] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h47 (consP h431 (consP h11779 (consP h99571 (nilP))))))))) (by decide +kernel)

private theorem h6977 : Nat.Prime 6977 :=
  lucas_prime _ 3 [2,2,2,2,2,2,109] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h109 (nilP)))))))) (by decide +kernel)

private theorem h1237 : Nat.Prime 1237 := trial_prime (by decide +kernel)
private theorem h517067 : Nat.Prime 517067 :=
  lucas_prime _ 2 [2,11,19,1237] (by decide) (by decide)
    (consP h2 (consP h11 (consP h19 (consP h1237 (nilP))))) (by decide +kernel)

private theorem h648000098718499 : Nat.Prime 648000098718499 :=
  lucas_prime _ 3 [2,3,3,17,587,6977,517067] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h17 (consP h587 (consP h6977 (consP h517067 (nilP)))))))) (by decide +kernel)

private theorem h1097 : Nat.Prime 1097 := trial_prime (by decide +kernel)
private theorem h17159 : Nat.Prime 17159 :=
  lucas_prime _ 7 [2,23,373] (by decide) (by decide)
    (consP h2 (consP h23 (consP h373 (nilP)))) (by decide +kernel)

private theorem h319463906961569 : Nat.Prime 319463906961569 :=
  lucas_prime _ 3 [2,2,2,2,2,251,1097,2113,17159] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h251 (consP h1097 (consP h2113 (consP h17159 (nilP)))))))))) (by decide +kernel)

private theorem h2579 : Nat.Prime 2579 := trial_prime (by decide +kernel)
private theorem h3557 : Nat.Prime 3557 := trial_prime (by decide +kernel)
private theorem h8196029 : Nat.Prime 8196029 :=
  lucas_prime _ 2 [2,2,31,157,421] (by decide) (by decide)
    (consP h2 (consP h2 (consP h31 (consP h157 (consP h421 (nilP)))))) (by decide +kernel)

private theorem h360625277 : Nat.Prime 360625277 :=
  lucas_prime _ 2 [2,2,11,8196029] (by decide) (by decide)
    (consP h2 (consP h2 (consP h11 (consP h8196029 (nilP))))) (by decide +kernel)

private theorem h2587010101260428843 : Nat.Prime 2587010101260428843 :=
  lucas_prime _ 2 [2,17,23,2579,3557,360625277] (by decide) (by decide)
    (consP h2 (consP h17 (consP h23 (consP h2579 (consP h3557 (consP h360625277 (nilP))))))) (by decide +kernel)

private theorem h2549 : Nat.Prime 2549 := trial_prime (by decide +kernel)
private theorem h2599981 : Nat.Prime 2599981 :=
  lucas_prime _ 2 [2,2,3,5,17,2549] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h17 (consP h2549 (nilP))))))) (by decide +kernel)

private theorem h1523 : Nat.Prime 1523 := trial_prime (by decide +kernel)
private theorem h21323 : Nat.Prime 21323 :=
  lucas_prime _ 5 [2,7,1523] (by decide) (by decide)
    (consP h2 (consP h7 (consP h1523 (nilP)))) (by decide +kernel)

private theorem h3624911 : Nat.Prime 3624911 :=
  lucas_prime _ 11 [2,5,17,21323] (by decide) (by decide)
    (consP h2 (consP h5 (consP h17 (consP h21323 (nilP))))) (by decide +kernel)

private theorem h43498933 : Nat.Prime 43498933 :=
  lucas_prime _ 2 [2,2,3,3624911] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3624911 (nilP))))) (by decide +kernel)

private theorem h41758975681 : Nat.Prime 41758975681 :=
  lucas_prime _ 7 [2,2,2,2,2,2,3,5,43498933] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h43498933 (nilP)))))))))) (by decide +kernel)

private theorem h1954305780301117099 : Nat.Prime 1954305780301117099 :=
  lucas_prime _ 2 [2,3,3,2599981,41758975681] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h2599981 (consP h41758975681 (nilP)))))) (by decide +kernel)

private theorem h1753 : Nat.Prime 1753 := trial_prime (by decide +kernel)
private theorem h38567 : Nat.Prime 38567 :=
  lucas_prime _ 5 [2,11,1753] (by decide) (by decide)
    (consP h2 (consP h11 (consP h1753 (nilP)))) (by decide +kernel)

private theorem h36355413953 : Nat.Prime 36355413953 :=
  lucas_prime _ 3 [2,2,2,2,2,2,11,13,103,38567] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h11 (consP h13 (consP h103 (consP h38567 (nilP))))))))))) (by decide +kernel)

private theorem h24430838176417 : Nat.Prime 24430838176417 :=
  lucas_prime _ 10 [2,2,2,2,2,3,7,36355413953] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h7 (consP h36355413953 (nilP))))))))) (by decide +kernel)

private theorem h244308381764171 : Nat.Prime 244308381764171 :=
  lucas_prime _ 2 [2,5,24430838176417] (by decide) (by decide)
    (consP h2 (consP h5 (consP h24430838176417 (nilP)))) (by decide +kernel)

private theorem h10567 : Nat.Prime 10567 :=
  lucas_prime _ 6 [2,3,3,587] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h587 (nilP))))) (by decide +kernel)

private theorem h17477 : Nat.Prime 17477 :=
  lucas_prime _ 2 [2,2,17,257] (by decide) (by decide)
    (consP h2 (consP h2 (consP h17 (consP h257 (nilP))))) (by decide +kernel)

private theorem h523 : Nat.Prime 523 := trial_prime (by decide +kernel)
private theorem h5231 : Nat.Prime 5231 :=
  lucas_prime _ 7 [2,5,523] (by decide) (by decide)
    (consP h2 (consP h5 (consP h523 (nilP)))) (by decide +kernel)

private theorem h4435889 : Nat.Prime 4435889 :=
  lucas_prime _ 3 [2,2,2,2,53,5231] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h53 (consP h5231 (nilP))))))) (by decide +kernel)

private theorem h35487113 : Nat.Prime 35487113 :=
  lucas_prime _ 3 [2,2,2,4435889] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h4435889 (nilP))))) (by decide +kernel)

private theorem h26214963321247469 : Nat.Prime 26214963321247469 :=
  lucas_prime _ 2 [2,2,10567,17477,35487113] (by decide) (by decide)
    (consP h2 (consP h2 (consP h10567 (consP h17477 (consP h35487113 (nilP)))))) (by decide +kernel)

private theorem h46183 : Nat.Prime 46183 :=
  lucas_prime _ 3 [2,3,43,179] (by decide) (by decide)
    (consP h2 (consP h3 (consP h43 (consP h179 (nilP))))) (by decide +kernel)

private theorem h1662589 : Nat.Prime 1662589 :=
  lucas_prime _ 2 [2,2,3,3,46183] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h46183 (nilP)))))) (by decide +kernel)

private theorem h1213657 : Nat.Prime 1213657 :=
  lucas_prime _ 5 [2,2,2,3,61,829] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h61 (consP h829 (nilP))))))) (by decide +kernel)

private theorem h92237933 : Nat.Prime 92237933 :=
  lucas_prime _ 2 [2,2,19,1213657] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h1213657 (nilP))))) (by decide +kernel)

private theorem h75756763757537279 : Nat.Prime 75756763757537279 :=
  lucas_prime _ 7 [2,13,19,1662589,92237933] (by decide) (by decide)
    (consP h2 (consP h13 (consP h19 (consP h1662589 (consP h92237933 (nilP)))))) (by decide +kernel)

private theorem h1259 : Nat.Prime 1259 := trial_prime (by decide +kernel)
private theorem h574889617 : Nat.Prime 574889617 :=
  lucas_prime _ 5 [2,2,2,2,3,3,3,7,151,1259] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h7 (consP h151 (consP h1259 (nilP))))))))))) (by decide +kernel)

private theorem h1554601555161359 : Nat.Prime 1554601555161359 :=
  lucas_prime _ 11 [2,11,101,1217,574889617] (by decide) (by decide)
    (consP h2 (consP h11 (consP h101 (consP h1217 (consP h574889617 (nilP)))))) (by decide +kernel)

private theorem h1433 : Nat.Prime 1433 := trial_prime (by decide +kernel)
private theorem h1842839 : Nat.Prime 1842839 :=
  lucas_prime _ 13 [2,643,1433] (by decide) (by decide)
    (consP h2 (consP h643 (consP h1433 (nilP)))) (by decide +kernel)

private theorem h197 : Nat.Prime 197 := trial_prime (by decide +kernel)
private theorem h15761 : Nat.Prime 15761 :=
  lucas_prime _ 3 [2,2,2,2,5,197] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h197 (nilP))))))) (by decide +kernel)

private theorem h76157153 : Nat.Prime 76157153 :=
  lucas_prime _ 3 [2,2,2,2,2,151,15761] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h151 (consP h15761 (nilP)))))))) (by decide +kernel)

private theorem h561381486709469 : Nat.Prime 561381486709469 :=
  lucas_prime _ 2 [2,2,1842839,76157153] (by decide) (by decide)
    (consP h2 (consP h2 (consP h1842839 (consP h76157153 (nilP))))) (by decide +kernel)

private theorem h5531 : Nat.Prime 5531 :=
  lucas_prime _ 10 [2,5,7,79] (by decide) (by decide)
    (consP h2 (consP h5 (consP h7 (consP h79 (nilP))))) (by decide +kernel)

private theorem h2996809 : Nat.Prime 2996809 :=
  lucas_prime _ 19 [2,2,2,3,23,61,89] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h23 (consP h61 (consP h89 (nilP)))))))) (by decide +kernel)

private theorem h104822517061597 : Nat.Prime 104822517061597 :=
  lucas_prime _ 2 [2,2,3,17,31,5531,2996809] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h17 (consP h31 (consP h5531 (consP h2996809 (nilP)))))))) (by decide +kernel)

private theorem h28092434572507997 : Nat.Prime 28092434572507997 :=
  lucas_prime _ 2 [2,2,67,104822517061597] (by decide) (by decide)
    (consP h2 (consP h2 (consP h67 (consP h104822517061597 (nilP))))) (by decide +kernel)

private theorem h418837 : Nat.Prime 418837 :=
  lucas_prime _ 5 [2,2,3,11,19,167] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h11 (consP h19 (consP h167 (nilP))))))) (by decide +kernel)

private theorem h281 : Nat.Prime 281 := trial_prime (by decide +kernel)
private theorem h14474311 : Nat.Prime 14474311 :=
  lucas_prime _ 6 [2,3,5,17,101,281] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h17 (consP h101 (consP h281 (nilP))))))) (by decide +kernel)

private theorem h50705721197111749 : Nat.Prime 50705721197111749 :=
  lucas_prime _ 2 [2,2,3,17,41,418837,14474311] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h17 (consP h41 (consP h418837 (consP h14474311 (nilP)))))))) (by decide +kernel)

private theorem h3659 : Nat.Prime 3659 := trial_prime (by decide +kernel)
private theorem h73181 : Nat.Prime 73181 :=
  lucas_prime _ 2 [2,2,5,3659] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h3659 (nilP))))) (by decide +kernel)

private theorem h8537295461 : Nat.Prime 8537295461 :=
  lucas_prime _ 2 [2,2,5,19,307,73181] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h19 (consP h307 (consP h73181 (nilP))))))) (by decide +kernel)

private theorem h7019005761624839 : Nat.Prime 7019005761624839 :=
  lucas_prime _ 11 [2,23,61,293,8537295461] (by decide) (by decide)
    (consP h2 (consP h23 (consP h61 (consP h293 (consP h8537295461 (nilP)))))) (by decide +kernel)

private theorem h224608184371994849 : Nat.Prime 224608184371994849 :=
  lucas_prime _ 3 [2,2,2,2,2,7019005761624839] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h7019005761624839 (nilP))))))) (by decide +kernel)

private theorem h3079 : Nat.Prime 3079 := trial_prime (by decide +kernel)
private theorem h34057 : Nat.Prime 34057 :=
  lucas_prime _ 5 [2,2,2,3,3,11,43] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h11 (consP h43 (nilP)))))))) (by decide +kernel)

private theorem h46317535598107 : Nat.Prime 46317535598107 :=
  lucas_prime _ 2 [2,3,3,53,463,3079,34057] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h53 (consP h463 (consP h3079 (consP h34057 (nilP)))))))) (by decide +kernel)

private theorem h463175355981071 : Nat.Prime 463175355981071 :=
  lucas_prime _ 13 [2,5,46317535598107] (by decide) (by decide)
    (consP h2 (consP h5 (consP h46317535598107 (nilP)))) (by decide +kernel)

private theorem h337 : Nat.Prime 337 := trial_prime (by decide +kernel)
private theorem h5839 : Nat.Prime 5839 :=
  lucas_prime _ 6 [2,3,7,139] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h139 (nilP))))) (by decide +kernel)

private theorem h598193873 : Nat.Prime 598193873 :=
  lucas_prime _ 3 [2,2,2,2,19,337,5839] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h19 (consP h337 (consP h5839 (nilP)))))))) (by decide +kernel)

private theorem h223724508503 : Nat.Prime 223724508503 :=
  lucas_prime _ 10 [2,11,17,598193873] (by decide) (by decide)
    (consP h2 (consP h11 (consP h17 (consP h598193873 (nilP))))) (by decide +kernel)

private theorem h334244415703483 : Nat.Prime 334244415703483 :=
  lucas_prime _ 2 [2,3,3,83,223724508503] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h83 (consP h223724508503 (nilP)))))) (by decide +kernel)

private theorem h83089 : Nat.Prime 83089 :=
  lucas_prime _ 7 [2,2,2,2,3,3,577] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h577 (nilP)))))))) (by decide +kernel)

private theorem h59707 : Nat.Prime 59707 :=
  lucas_prime _ 3 [2,3,3,31,107] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h31 (consP h107 (nilP)))))) (by decide +kernel)

private theorem h6493494493 : Nat.Prime 6493494493 :=
  lucas_prime _ 2 [2,2,3,3,3,19,53,59707] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h19 (consP h53 (consP h59707 (nilP))))))))) (by decide +kernel)

private theorem h142856878847 : Nat.Prime 142856878847 :=
  lucas_prime _ 5 [2,11,6493494493] (by decide) (by decide)
    (consP h2 (consP h11 (consP h6493494493 (nilP)))) (by decide +kernel)

private theorem h857141273083 : Nat.Prime 857141273083 :=
  lucas_prime _ 2 [2,3,142856878847] (by decide) (by decide)
    (consP h2 (consP h3 (consP h142856878847 (nilP)))) (by decide +kernel)

private theorem h284876044956773549 : Nat.Prime 284876044956773549 :=
  lucas_prime _ 2 [2,2,83089,857141273083] (by decide) (by decide)
    (consP h2 (consP h2 (consP h83089 (consP h857141273083 (nilP))))) (by decide +kernel)

private theorem h967 : Nat.Prime 967 := trial_prime (by decide +kernel)
private theorem h102503 : Nat.Prime 102503 :=
  lucas_prime _ 5 [2,53,967] (by decide) (by decide)
    (consP h2 (consP h53 (consP h967 (nilP)))) (by decide +kernel)

private theorem h424811 : Nat.Prime 424811 :=
  lucas_prime _ 2 [2,5,23,1847] (by decide) (by decide)
    (consP h2 (consP h5 (consP h23 (consP h1847 (nilP))))) (by decide +kernel)

private theorem h145285363 : Nat.Prime 145285363 :=
  lucas_prime _ 3 [2,3,3,19,424811] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h19 (consP h424811 (nilP)))))) (by decide +kernel)

private theorem h1370081071850189 : Nat.Prime 1370081071850189 :=
  lucas_prime _ 2 [2,2,23,102503,145285363] (by decide) (by decide)
    (consP h2 (consP h2 (consP h23 (consP h102503 (consP h145285363 (nilP)))))) (by decide +kernel)

private theorem h532981 : Nat.Prime 532981 :=
  lucas_prime _ 10 [2,2,3,3,3,3,5,7,47] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h5 (consP h7 (consP h47 (nilP)))))))))) (by decide +kernel)

private theorem h3037 : Nat.Prime 3037 := trial_prime (by decide +kernel)
private theorem h12149 : Nat.Prime 12149 :=
  lucas_prime _ 2 [2,2,3037] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3037 (nilP)))) (by decide +kernel)

private theorem h42570097 : Nat.Prime 42570097 :=
  lucas_prime _ 7 [2,2,2,2,3,73,12149] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h73 (consP h12149 (nilP)))))))) (by decide +kernel)

private theorem h635293480336397 : Nat.Prime 635293480336397 :=
  lucas_prime _ 2 [2,2,7,532981,42570097] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7 (consP h532981 (consP h42570097 (nilP)))))) (by decide +kernel)

private theorem h1439 : Nat.Prime 1439 := trial_prime (by decide +kernel)
private theorem h25903 : Nat.Prime 25903 :=
  lucas_prime _ 5 [2,3,3,1439] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h1439 (nilP))))) (by decide +kernel)

private theorem h1334975344441 : Nat.Prime 1334975344441 :=
  lucas_prime _ 17 [2,2,2,3,5,23,71,263,25903] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h23 (consP h71 (consP h263 (consP h25903 (nilP)))))))))) (by decide +kernel)

private theorem h1145408845530379 : Nat.Prime 1145408845530379 :=
  lucas_prime _ 3 [2,3,11,13,1334975344441] (by decide) (by decide)
    (consP h2 (consP h3 (consP h11 (consP h13 (consP h1334975344441 (nilP)))))) (by decide +kernel)

private theorem h5279 : Nat.Prime 5279 :=
  lucas_prime _ 7 [2,7,13,29] (by decide) (by decide)
    (consP h2 (consP h7 (consP h13 (consP h29 (nilP))))) (by decide +kernel)

private theorem h601807 : Nat.Prime 601807 :=
  lucas_prime _ 3 [2,3,19,5279] (by decide) (by decide)
    (consP h2 (consP h3 (consP h19 (consP h5279 (nilP))))) (by decide +kernel)

private theorem h219568080337 : Nat.Prime 219568080337 :=
  lucas_prime _ 10 [2,2,2,2,3,11,691,601807] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h11 (consP h691 (consP h601807 (nilP))))))))) (by decide +kernel)

private theorem h33449879630859929 : Nat.Prime 33449879630859929 :=
  lucas_prime _ 3 [2,2,2,137,139,219568080337] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h137 (consP h139 (consP h219568080337 (nilP))))))) (by decide +kernel)

private theorem h10856801 : Nat.Prime 10856801 :=
  lucas_prime _ 3 [2,2,2,2,2,5,5,41,331] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h5 (consP h41 (consP h331 (nilP)))))))))) (by decide +kernel)

private theorem h124505793869 : Nat.Prime 124505793869 :=
  lucas_prime _ 2 [2,2,47,61,10856801] (by decide) (by decide)
    (consP h2 (consP h2 (consP h47 (consP h61 (consP h10856801 (nilP)))))) (by decide +kernel)

private theorem h103163259695563759 : Nat.Prime 103163259695563759 :=
  lucas_prime _ 3 [2,3,197,701,124505793869] (by decide) (by decide)
    (consP h2 (consP h3 (consP h197 (consP h701 (consP h124505793869 (nilP)))))) (by decide +kernel)

private theorem h14593 : Nat.Prime 14593 :=
  lucas_prime _ 5 [2,2,2,2,2,2,2,2,3,19] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h19 (nilP))))))))))) (by decide +kernel)

private theorem h87559 : Nat.Prime 87559 :=
  lucas_prime _ 3 [2,3,14593] (by decide) (by decide)
    (consP h2 (consP h3 (consP h14593 (nilP)))) (by decide +kernel)

private theorem h354121026102421 : Nat.Prime 354121026102421 :=
  lucas_prime _ 11 [2,2,3,5,17,41,97,997,87559] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h17 (consP h41 (consP h97 (consP h997 (consP h87559 (nilP)))))))))) (by decide +kernel)

private theorem h6374178469843579 : Nat.Prime 6374178469843579 :=
  lucas_prime _ 3 [2,3,3,354121026102421] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h354121026102421 (nilP))))) (by decide +kernel)

private theorem h811 : Nat.Prime 811 := trial_prime (by decide +kernel)
private theorem h155381 : Nat.Prime 155381 :=
  lucas_prime _ 2 [2,2,5,17,457] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h17 (consP h457 (nilP)))))) (by decide +kernel)

private theorem h1361 : Nat.Prime 1361 := trial_prime (by decide +kernel)
private theorem h18642979 : Nat.Prime 18642979 :=
  lucas_prime _ 2 [2,3,3,761,1361] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h761 (consP h1361 (nilP)))))) (by decide +kernel)

private theorem h4698552375838379 : Nat.Prime 4698552375838379 :=
  lucas_prime _ 2 [2,811,155381,18642979] (by decide) (by decide)
    (consP h2 (consP h811 (consP h155381 (consP h18642979 (nilP))))) (by decide +kernel)

private theorem h241 : Nat.Prime 241 := trial_prime (by decide +kernel)
private theorem h719 : Nat.Prime 719 := trial_prime (by decide +kernel)
private theorem h346559 : Nat.Prime 346559 :=
  lucas_prime _ 11 [2,241,719] (by decide) (by decide)
    (consP h2 (consP h241 (consP h719 (nilP)))) (by decide +kernel)

private theorem h3863 : Nat.Prime 3863 := trial_prime (by decide +kernel)
private theorem h54083 : Nat.Prime 54083 :=
  lucas_prime _ 2 [2,7,3863] (by decide) (by decide)
    (consP h2 (consP h7 (consP h3863 (nilP)))) (by decide +kernel)

private theorem h74418209 : Nat.Prime 74418209 :=
  lucas_prime _ 3 [2,2,2,2,2,43,54083] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h43 (consP h54083 (nilP)))))))) (by decide +kernel)

private theorem h34197937923093907 : Nat.Prime 34197937923093907 :=
  lucas_prime _ 2 [2,3,13,17,346559,74418209] (by decide) (by decide)
    (consP h2 (consP h3 (consP h13 (consP h17 (consP h346559 (consP h74418209 (nilP))))))) (by decide +kernel)

private theorem h7333 : Nat.Prime 7333 :=
  lucas_prime _ 6 [2,2,3,13,47] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h13 (consP h47 (nilP)))))) (by decide +kernel)

private theorem h29333 : Nat.Prime 29333 :=
  lucas_prime _ 2 [2,2,7333] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7333 (nilP)))) (by decide +kernel)

private theorem h3797743511 : Nat.Prime 3797743511 :=
  lucas_prime _ 11 [2,5,11,11,107,29333] (by decide) (by decide)
    (consP h2 (consP h5 (consP h11 (consP h11 (consP h107 (consP h29333 (nilP))))))) (by decide +kernel)

private theorem h10978433391241559 : Nat.Prime 10978433391241559 :=
  lucas_prime _ 11 [2,11,23,29,197,3797743511] (by decide) (by decide)
    (consP h2 (consP h11 (consP h23 (consP h29 (consP h197 (consP h3797743511 (nilP))))))) (by decide +kernel)

private theorem h601 : Nat.Prime 601 := trial_prime (by decide +kernel)
private theorem h45677 : Nat.Prime 45677 :=
  lucas_prime _ 2 [2,2,19,601] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h601 (nilP))))) (by decide +kernel)

private theorem h7069 : Nat.Prime 7069 :=
  lucas_prime _ 2 [2,2,3,19,31] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h19 (consP h31 (nilP)))))) (by decide +kernel)

private theorem h28277 : Nat.Prime 28277 :=
  lucas_prime _ 2 [2,2,7069] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7069 (nilP)))) (by decide +kernel)

private theorem h8878979 : Nat.Prime 8878979 :=
  lucas_prime _ 2 [2,157,28277] (by decide) (by decide)
    (consP h2 (consP h157 (consP h28277 (nilP)))) (by decide +kernel)

private theorem h5931795500450159 : Nat.Prime 5931795500450159 :=
  lucas_prime _ 7 [2,71,103,45677,8878979] (by decide) (by decide)
    (consP h2 (consP h71 (consP h103 (consP h45677 (consP h8878979 (nilP)))))) (by decide +kernel)

private theorem h773 : Nat.Prime 773 := trial_prime (by decide +kernel)
private theorem h10427 : Nat.Prime 10427 :=
  lucas_prime _ 2 [2,13,401] (by decide) (by decide)
    (consP h2 (consP h13 (consP h401 (nilP)))) (by decide +kernel)

private theorem h62563 : Nat.Prime 62563 :=
  lucas_prime _ 3 [2,3,10427] (by decide) (by decide)
    (consP h2 (consP h3 (consP h10427 (nilP)))) (by decide +kernel)

private theorem h53178551 : Nat.Prime 53178551 :=
  lucas_prime _ 31 [2,5,5,17,62563] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h17 (consP h62563 (nilP)))))) (by decide +kernel)

private theorem h957213919 : Nat.Prime 957213919 :=
  lucas_prime _ 6 [2,3,3,53178551] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h53178551 (nilP))))) (by decide +kernel)

private theorem h3828855677 : Nat.Prime 3828855677 :=
  lucas_prime _ 2 [2,2,957213919] (by decide) (by decide)
    (consP h2 (consP h2 (consP h957213919 (nilP)))) (by decide +kernel)

private theorem h4700012236053749 : Nat.Prime 4700012236053749 :=
  lucas_prime _ 2 [2,2,397,773,3828855677] (by decide) (by decide)
    (consP h2 (consP h2 (consP h397 (consP h773 (consP h3828855677 (nilP)))))) (by decide +kernel)

private theorem h8017 : Nat.Prime 8017 :=
  lucas_prime _ 5 [2,2,2,2,3,167] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h167 (nilP))))))) (by decide +kernel)

private theorem h128273 : Nat.Prime 128273 :=
  lucas_prime _ 3 [2,2,2,2,8017] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h8017 (nilP)))))) (by decide +kernel)

private theorem h44269 : Nat.Prime 44269 :=
  lucas_prime _ 2 [2,2,3,7,17,31] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h17 (consP h31 (nilP))))))) (by decide +kernel)

private theorem h531229 : Nat.Prime 531229 :=
  lucas_prime _ 6 [2,2,3,44269] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h44269 (nilP))))) (by decide +kernel)

private theorem h13494279059 : Nat.Prime 13494279059 :=
  lucas_prime _ 2 [2,13,977,531229] (by decide) (by decide)
    (consP h2 (consP h13 (consP h977 (consP h531229 (nilP))))) (by decide +kernel)

private theorem h6923806630940429 : Nat.Prime 6923806630940429 :=
  lucas_prime _ 2 [2,2,128273,13494279059] (by decide) (by decide)
    (consP h2 (consP h2 (consP h128273 (consP h13494279059 (nilP))))) (by decide +kernel)

private theorem h49433 : Nat.Prime 49433 :=
  lucas_prime _ 3 [2,2,2,37,167] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h37 (consP h167 (nilP)))))) (by decide +kernel)

private theorem h98867 : Nat.Prime 98867 :=
  lucas_prime _ 2 [2,49433] (by decide) (by decide)
    (consP h2 (consP h49433 (nilP))) (by decide +kernel)

private theorem h24137 : Nat.Prime 24137 :=
  lucas_prime _ 3 [2,2,2,7,431] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h7 (consP h431 (nilP)))))) (by decide +kernel)

private theorem h11006473 : Nat.Prime 11006473 :=
  lucas_prime _ 15 [2,2,2,3,19,24137] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h19 (consP h24137 (nilP))))))) (by decide +kernel)

private theorem h330194191 : Nat.Prime 330194191 :=
  lucas_prime _ 6 [2,3,5,11006473] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h11006473 (nilP))))) (by decide +kernel)

private theorem h5484411925708297 : Nat.Prime 5484411925708297 :=
  lucas_prime _ 10 [2,2,2,3,7,98867,330194191] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h7 (consP h98867 (consP h330194191 (nilP)))))))) (by decide +kernel)

private theorem h322139 : Nat.Prime 322139 :=
  lucas_prime _ 2 [2,23,47,149] (by decide) (by decide)
    (consP h2 (consP h23 (consP h47 (consP h149 (nilP))))) (by decide +kernel)

private theorem h9192867757441 : Nat.Prime 9192867757441 :=
  lucas_prime _ 23 [2,2,2,2,2,2,2,3,5,89,167,322139] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h89 (consP h167 (consP h322139 (nilP))))))))))))) (by decide +kernel)

private theorem h54385005653020957 : Nat.Prime 54385005653020957 :=
  lucas_prime _ 2 [2,2,3,17,29,9192867757441] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h17 (consP h29 (consP h9192867757441 (nilP))))))) (by decide +kernel)

private theorem h21493 : Nat.Prime 21493 :=
  lucas_prime _ 2 [2,2,3,3,3,199] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h199 (nilP))))))) (by decide +kernel)

private theorem h223133 : Nat.Prime 223133 :=
  lucas_prime _ 2 [2,2,7,13,613] (by decide) (by decide)
    (consP h2 (consP h2 (consP h7 (consP h13 (consP h613 (nilP)))))) (by decide +kernel)

private theorem h568116699971 : Nat.Prime 568116699971 :=
  lucas_prime _ 2 [2,5,17,17,881,223133] (by decide) (by decide)
    (consP h2 (consP h5 (consP h17 (consP h17 (consP h881 (consP h223133 (nilP))))))) (by decide +kernel)

private theorem h24421064464953407 : Nat.Prime 24421064464953407 :=
  lucas_prime _ 5 [2,21493,568116699971] (by decide) (by decide)
    (consP h2 (consP h21493 (consP h568116699971 (nilP)))) (by decide +kernel)

private theorem h8821 : Nat.Prime 8821 :=
  lucas_prime _ 2 [2,2,3,3,5,7,7] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h7 (consP h7 (nilP)))))))) (by decide +kernel)

private theorem h883 : Nat.Prime 883 := trial_prime (by decide +kernel)
private theorem h1783 : Nat.Prime 1783 := trial_prime (by decide +kernel)
private theorem h114113 : Nat.Prime 114113 :=
  lucas_prime _ 3 [2,2,2,2,2,2,1783] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h1783 (nilP)))))))) (by decide +kernel)

private theorem h36473 : Nat.Prime 36473 :=
  lucas_prime _ 3 [2,2,2,47,97] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h47 (consP h97 (nilP)))))) (by decide +kernel)

private theorem h218839 : Nat.Prime 218839 :=
  lucas_prime _ 6 [2,3,36473] (by decide) (by decide)
    (consP h2 (consP h3 (consP h36473 (nilP)))) (by decide +kernel)

private theorem h44101213909163 : Nat.Prime 44101213909163 :=
  lucas_prime _ 2 [2,883,114113,218839] (by decide) (by decide)
    (consP h2 (consP h883 (consP h114113 (consP h218839 (nilP))))) (by decide +kernel)

private theorem h2334100847356360939 : Nat.Prime 2334100847356360939 :=
  lucas_prime _ 3 [2,3,8821,44101213909163] (by decide) (by decide)
    (consP h2 (consP h3 (consP h8821 (consP h44101213909163 (nilP))))) (by decide +kernel)

private theorem h751 : Nat.Prime 751 := trial_prime (by decide +kernel)
private theorem h111149 : Nat.Prime 111149 :=
  lucas_prime _ 2 [2,2,37,751] (by decide) (by decide)
    (consP h2 (consP h2 (consP h37 (consP h751 (nilP))))) (by decide +kernel)

private theorem h2859529656107 : Nat.Prime 2859529656107 :=
  lucas_prime _ 2 [2,61,61,3457,111149] (by decide) (by decide)
    (consP h2 (consP h61 (consP h61 (consP h3457 (consP h111149 (nilP)))))) (by decide +kernel)

private theorem h1355417056994719 : Nat.Prime 1355417056994719 :=
  lucas_prime _ 6 [2,3,79,2859529656107] (by decide) (by decide)
    (consP h2 (consP h3 (consP h79 (consP h2859529656107 (nilP))))) (by decide +kernel)

private theorem h1187 : Nat.Prime 1187 := trial_prime (by decide +kernel)
private theorem h9497 : Nat.Prime 9497 :=
  lucas_prime _ 3 [2,2,2,1187] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h1187 (nilP))))) (by decide +kernel)

private theorem h1877 : Nat.Prime 1877 := trial_prime (by decide +kernel)
private theorem h442973 : Nat.Prime 442973 :=
  lucas_prime _ 2 [2,2,59,1877] (by decide) (by decide)
    (consP h2 (consP h2 (consP h59 (consP h1877 (nilP))))) (by decide +kernel)

private theorem h885947 : Nat.Prime 885947 :=
  lucas_prime _ 2 [2,442973] (by decide) (by decide)
    (consP h2 (consP h442973 (nilP))) (by decide +kernel)

private theorem h1004663899 : Nat.Prime 1004663899 :=
  lucas_prime _ 2 [2,3,3,3,3,7,885947] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h7 (consP h885947 (nilP)))))))) (by decide +kernel)

private theorem h2194497401224691 : Nat.Prime 2194497401224691 :=
  lucas_prime _ 6 [2,5,23,9497,1004663899] (by decide) (by decide)
    (consP h2 (consP h5 (consP h23 (consP h9497 (consP h1004663899 (nilP)))))) (by decide +kernel)

private theorem h547 : Nat.Prime 547 := trial_prime (by decide +kernel)
private theorem h978037 : Nat.Prime 978037 :=
  lucas_prime _ 2 [2,2,3,149,547] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h149 (consP h547 (nilP)))))) (by decide +kernel)

private theorem h5471 : Nat.Prime 5471 :=
  lucas_prime _ 7 [2,5,547] (by decide) (by decide)
    (consP h2 (consP h5 (consP h547 (nilP)))) (by decide +kernel)

private theorem h15034309 : Nat.Prime 15034309 :=
  lucas_prime _ 6 [2,2,3,229,5471] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h229 (consP h5471 (nilP)))))) (by decide +kernel)

private theorem h26643848174236597 : Nat.Prime 26643848174236597 :=
  lucas_prime _ 2 [2,2,3,151,978037,15034309] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h151 (consP h978037 (consP h15034309 (nilP))))))) (by decide +kernel)

private theorem h106575392696946389 : Nat.Prime 106575392696946389 :=
  lucas_prime _ 2 [2,2,26643848174236597] (by decide) (by decide)
    (consP h2 (consP h2 (consP h26643848174236597 (nilP)))) (by decide +kernel)

private theorem h1451 : Nat.Prime 1451 := trial_prime (by decide +kernel)
private theorem h1227547 : Nat.Prime 1227547 :=
  lucas_prime _ 2 [2,3,3,47,1451] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h47 (consP h1451 (nilP)))))) (by decide +kernel)

private theorem h1409 : Nat.Prime 1409 := trial_prime (by decide +kernel)
private theorem h7723 : Nat.Prime 7723 :=
  lucas_prime _ 3 [2,3,3,3,11,13] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h11 (consP h13 (nilP))))))) (by decide +kernel)

private theorem h99894070261 : Nat.Prime 99894070261 :=
  lucas_prime _ 7 [2,2,3,3,3,5,17,1409,7723] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h5 (consP h17 (consP h1409 (consP h7723 (nilP)))))))))) (by decide +kernel)

private theorem h7112230643467426487 : Nat.Prime 7112230643467426487 :=
  lucas_prime _ 5 [2,29,1227547,99894070261] (by decide) (by decide)
    (consP h2 (consP h29 (consP h1227547 (consP h99894070261 (nilP))))) (by decide +kernel)

private theorem h4643 : Nat.Prime 4643 := trial_prime (by decide +kernel)
private theorem h859 : Nat.Prime 859 := trial_prime (by decide +kernel)
private theorem h18899 : Nat.Prime 18899 :=
  lucas_prime _ 2 [2,11,859] (by decide) (by decide)
    (consP h2 (consP h11 (consP h859 (nilP)))) (by decide +kernel)

private theorem h6433640506281449 : Nat.Prime 6433640506281449 :=
  lucas_prime _ 3 [2,2,2,31,239,1237,4643,18899] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h31 (consP h239 (consP h1237 (consP h4643 (consP h18899 (nilP))))))))) (by decide +kernel)

private theorem h3767 : Nat.Prime 3767 := trial_prime (by decide +kernel)
private theorem h30137 : Nat.Prime 30137 :=
  lucas_prime _ 3 [2,2,2,3767] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3767 (nilP))))) (by decide +kernel)

private theorem h542467 : Nat.Prime 542467 :=
  lucas_prime _ 2 [2,3,3,30137] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h30137 (nilP))))) (by decide +kernel)

private theorem h5023 : Nat.Prime 5023 :=
  lucas_prime _ 3 [2,3,3,3,3,31] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h31 (nilP))))))) (by decide +kernel)

private theorem h25275737 : Nat.Prime 25275737 :=
  lucas_prime _ 3 [2,2,2,17,37,5023] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h17 (consP h37 (consP h5023 (nilP))))))) (by decide +kernel)

private theorem h11727941969 : Nat.Prime 11727941969 :=
  lucas_prime _ 3 [2,2,2,2,29,25275737] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h29 (consP h25275737 (nilP))))))) (by decide +kernel)

private theorem h12724042992195047 : Nat.Prime 12724042992195047 :=
  lucas_prime _ 5 [2,542467,11727941969] (by decide) (by decide)
    (consP h2 (consP h542467 (consP h11727941969 (nilP)))) (by decide +kernel)

private theorem h76344257953170283 : Nat.Prime 76344257953170283 :=
  lucas_prime _ 2 [2,3,12724042992195047] (by decide) (by decide)
    (consP h2 (consP h3 (consP h12724042992195047 (nilP)))) (by decide +kernel)

private theorem h46262341 : Nat.Prime 46262341 :=
  lucas_prime _ 2 [2,2,3,3,3,3,3,3,5,19,167] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h3 (consP h3 (consP h5 (consP h19 (consP h167 (nilP)))))))))))) (by decide +kernel)

private theorem h29947 : Nat.Prime 29947 :=
  lucas_prime _ 3 [2,3,7,23,31] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h23 (consP h31 (nilP)))))) (by decide +kernel)

private theorem h86011257853 : Nat.Prime 86011257853 :=
  lucas_prime _ 2 [2,2,3,3,13,17,19,19,29947] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h13 (consP h17 (consP h19 (consP h19 (consP h29947 (nilP)))))))))) (by decide +kernel)

private theorem h15916328562537655493 : Nat.Prime 15916328562537655493 :=
  lucas_prime _ 2 [2,2,46262341,86011257853] (by decide) (by decide)
    (consP h2 (consP h2 (consP h46262341 (consP h86011257853 (nilP))))) (by decide +kernel)

private theorem h260269 : Nat.Prime 260269 :=
  lucas_prime _ 6 [2,2,3,23,23,41] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h23 (consP h23 (consP h41 (nilP))))))) (by decide +kernel)

private theorem h43725193 : Nat.Prime 43725193 :=
  lucas_prime _ 5 [2,2,2,3,7,260269] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h7 (consP h260269 (nilP))))))) (by decide +kernel)

private theorem h8073417449260351 : Nat.Prime 8073417449260351 :=
  lucas_prime _ 3 [2,3,3,5,5,11,11,3391,43725193] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h5 (consP h5 (consP h11 (consP h11 (consP h3391 (consP h43725193 (nilP)))))))))) (by decide +kernel)

private theorem h2543 : Nat.Prime 2543 := trial_prime (by decide +kernel)
private theorem h5849 : Nat.Prime 5849 :=
  lucas_prime _ 3 [2,2,2,17,43] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h17 (consP h43 (nilP)))))) (by decide +kernel)

private theorem h148740071 : Nat.Prime 148740071 :=
  lucas_prime _ 7 [2,5,2543,5849] (by decide) (by decide)
    (consP h2 (consP h5 (consP h2543 (consP h5849 (nilP))))) (by decide +kernel)

private theorem h66625437483173 : Nat.Prime 66625437483173 :=
  lucas_prime _ 2 [2,2,113,991,148740071] (by decide) (by decide)
    (consP h2 (consP h2 (consP h113 (consP h991 (consP h148740071 (nilP)))))) (by decide +kernel)

private theorem h3731024499057689 : Nat.Prime 3731024499057689 :=
  lucas_prime _ 3 [2,2,2,7,66625437483173] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h7 (consP h66625437483173 (nilP)))))) (by decide +kernel)

private theorem h2687 : Nat.Prime 2687 := trial_prime (by decide +kernel)
private theorem h11677 : Nat.Prime 11677 :=
  lucas_prime _ 2 [2,2,3,7,139] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h139 (nilP)))))) (by decide +kernel)

private theorem h977804749237 : Nat.Prime 977804749237 :=
  lucas_prime _ 5 [2,2,3,7,7,53,2687,11677] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h7 (consP h53 (consP h2687 (consP h11677 (nilP))))))))) (by decide +kernel)

private theorem h4022688738361019 : Nat.Prime 4022688738361019 :=
  lucas_prime _ 2 [2,11,11,17,977804749237] (by decide) (by decide)
    (consP h2 (consP h11 (consP h11 (consP h17 (consP h977804749237 (nilP)))))) (by decide +kernel)

private theorem h1103 : Nat.Prime 1103 := trial_prime (by decide +kernel)
private theorem h2969 : Nat.Prime 2969 := trial_prime (by decide +kernel)
private theorem h5939 : Nat.Prime 5939 :=
  lucas_prime _ 2 [2,2969] (by decide) (by decide)
    (consP h2 (consP h2969 (nilP))) (by decide +kernel)

private theorem h528559123 : Nat.Prime 528559123 :=
  lucas_prime _ 2 [2,3,7,13,163,5939] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h13 (consP h163 (consP h5939 (nilP))))))) (by decide +kernel)

private theorem h826666468373 : Nat.Prime 826666468373 :=
  lucas_prime _ 2 [2,2,17,23,528559123] (by decide) (by decide)
    (consP h2 (consP h2 (consP h17 (consP h23 (consP h528559123 (nilP)))))) (by decide +kernel)

private theorem h906342235927726487 : Nat.Prime 906342235927726487 :=
  lucas_prime _ 5 [2,7,71,1103,826666468373] (by decide) (by decide)
    (consP h2 (consP h7 (consP h71 (consP h1103 (consP h826666468373 (nilP)))))) (by decide +kernel)

private theorem h4363 : Nat.Prime 4363 := trial_prime (by decide +kernel)
private theorem h2462797 : Nat.Prime 2462797 :=
  lucas_prime _ 5 [2,2,3,3,7,29,337] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h7 (consP h29 (consP h337 (nilP)))))))) (by decide +kernel)

private theorem h42293 : Nat.Prime 42293 :=
  lucas_prime _ 2 [2,2,97,109] (by decide) (by decide)
    (consP h2 (consP h2 (consP h97 (consP h109 (nilP))))) (by decide +kernel)

private theorem h2791339 : Nat.Prime 2791339 :=
  lucas_prime _ 3 [2,3,11,42293] (by decide) (by decide)
    (consP h2 (consP h3 (consP h11 (consP h42293 (nilP))))) (by decide +kernel)

private theorem h119973796952573717 : Nat.Prime 119973796952573717 :=
  lucas_prime _ 2 [2,2,4363,2462797,2791339] (by decide) (by decide)
    (consP h2 (consP h2 (consP h4363 (consP h2462797 (consP h2791339 (nilP)))))) (by decide +kernel)

private theorem h14149 : Nat.Prime 14149 :=
  lucas_prime _ 6 [2,2,3,3,3,131] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h131 (nilP))))))) (by decide +kernel)

private theorem h21683 : Nat.Prime 21683 :=
  lucas_prime _ 2 [2,37,293] (by decide) (by decide)
    (consP h2 (consP h37 (consP h293 (nilP)))) (by decide +kernel)

private theorem h25577 : Nat.Prime 25577 :=
  lucas_prime _ 3 [2,2,2,23,139] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h23 (consP h139 (nilP)))))) (by decide +kernel)

private theorem h1679223460733627 : Nat.Prime 1679223460733627 :=
  lucas_prime _ 2 [2,107,14149,21683,25577] (by decide) (by decide)
    (consP h2 (consP h107 (consP h14149 (consP h21683 (consP h25577 (nilP)))))) (by decide +kernel)

private theorem h4481 : Nat.Prime 4481 := trial_prime (by decide +kernel)
private theorem h4931 : Nat.Prime 4931 := trial_prime (by decide +kernel)
private theorem h2713 : Nat.Prime 2713 := trial_prime (by decide +kernel)
private theorem h16141 : Nat.Prime 16141 :=
  lucas_prime _ 6 [2,2,3,5,269] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h269 (nilP)))))) (by decide +kernel)

private theorem h290539 : Nat.Prime 290539 :=
  lucas_prime _ 3 [2,3,3,16141] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h16141 (nilP))))) (by decide +kernel)

private theorem h3152929229 : Nat.Prime 3152929229 :=
  lucas_prime _ 2 [2,2,2713,290539] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2713 (consP h290539 (nilP))))) (by decide +kernel)

private theorem h139333056680719439 : Nat.Prime 139333056680719439 :=
  lucas_prime _ 13 [2,4481,4931,3152929229] (by decide) (by decide)
    (consP h2 (consP h4481 (consP h4931 (consP h3152929229 (nilP))))) (by decide +kernel)

private theorem h81197 : Nat.Prime 81197 :=
  lucas_prime _ 2 [2,2,53,383] (by decide) (by decide)
    (consP h2 (consP h2 (consP h53 (consP h383 (nilP))))) (by decide +kernel)

private theorem h276173 : Nat.Prime 276173 :=
  lucas_prime _ 2 [2,2,13,47,113] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h47 (consP h113 (nilP)))))) (by decide +kernel)

private theorem h43082989 : Nat.Prime 43082989 :=
  lucas_prime _ 6 [2,2,3,13,276173] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h13 (consP h276173 (nilP)))))) (by decide +kernel)

private theorem h947825759 : Nat.Prime 947825759 :=
  lucas_prime _ 11 [2,11,43082989] (by decide) (by decide)
    (consP h2 (consP h11 (consP h43082989 (nilP)))) (by decide +kernel)

private theorem h5849006219667749 : Nat.Prime 5849006219667749 :=
  lucas_prime _ 2 [2,2,19,81197,947825759] (by decide) (by decide)
    (consP h2 (consP h2 (consP h19 (consP h81197 (consP h947825759 (nilP)))))) (by decide +kernel)

private theorem h809 : Nat.Prime 809 := trial_prime (by decide +kernel)
private theorem h19417 : Nat.Prime 19417 :=
  lucas_prime _ 5 [2,2,2,3,809] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h809 (nilP)))))) (by decide +kernel)

private theorem h582511 : Nat.Prime 582511 :=
  lucas_prime _ 3 [2,3,5,19417] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h19417 (nilP))))) (by decide +kernel)

private theorem h2575543 : Nat.Prime 2575543 :=
  lucas_prime _ 6 [2,3,31,61,227] (by decide) (by decide)
    (consP h2 (consP h3 (consP h31 (consP h61 (consP h227 (nilP)))))) (by decide +kernel)

private theorem h63011849395867 : Nat.Prime 63011849395867 :=
  lucas_prime _ 3 [2,3,7,582511,2575543] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h582511 (consP h2575543 (nilP)))))) (by decide +kernel)

private theorem h6301184939586701 : Nat.Prime 6301184939586701 :=
  lucas_prime _ 2 [2,2,5,5,63011849395867] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h5 (consP h63011849395867 (nilP)))))) (by decide +kernel)

private theorem h88867 : Nat.Prime 88867 :=
  lucas_prime _ 2 [2,3,3,4937] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h4937 (nilP))))) (by decide +kernel)

private theorem h33186314747 : Nat.Prime 33186314747 :=
  lucas_prime _ 2 [2,13,53,271,88867] (by decide) (by decide)
    (consP h2 (consP h13 (consP h53 (consP h271 (consP h88867 (nilP)))))) (by decide +kernel)

private theorem h4646084064581 : Nat.Prime 4646084064581 :=
  lucas_prime _ 3 [2,2,5,7,33186314747] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h7 (consP h33186314747 (nilP)))))) (by decide +kernel)

private theorem h126698712441123871 : Nat.Prime 126698712441123871 :=
  lucas_prime _ 3 [2,3,3,3,5,101,4646084064581] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h5 (consP h101 (consP h4646084064581 (nilP)))))))) (by decide +kernel)

private theorem h129221 : Nat.Prime 129221 :=
  lucas_prime _ 2 [2,2,5,7,13,71] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h7 (consP h13 (consP h71 (nilP))))))) (by decide +kernel)

private theorem h258443 : Nat.Prime 258443 :=
  lucas_prime _ 2 [2,129221] (by decide) (by decide)
    (consP h2 (consP h129221 (nilP))) (by decide +kernel)

private theorem h6837505825314181 : Nat.Prime 6837505825314181 :=
  lucas_prime _ 6 [2,2,3,5,61,61,163,727,258443] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h61 (consP h61 (consP h163 (consP h727 (consP h258443 (nilP)))))))))) (by decide +kernel)

private theorem h697425594182046463 : Nat.Prime 697425594182046463 :=
  lucas_prime _ 3 [2,3,17,6837505825314181] (by decide) (by decide)
    (consP h2 (consP h3 (consP h17 (consP h6837505825314181 (nilP))))) (by decide +kernel)

private theorem h36266130897466416077 : Nat.Prime 36266130897466416077 :=
  lucas_prime _ 2 [2,2,13,697425594182046463] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h697425594182046463 (nilP))))) (by decide +kernel)

private theorem h10627 : Nat.Prime 10627 :=
  lucas_prime _ 5 [2,3,7,11,23] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h11 (consP h23 (nilP)))))) (by decide +kernel)

private theorem h221713 : Nat.Prime 221713 :=
  lucas_prime _ 5 [2,2,2,2,3,31,149] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h31 (consP h149 (nilP)))))))) (by decide +kernel)

private theorem h8708308412497 : Nat.Prime 8708308412497 :=
  lucas_prime _ 5 [2,2,2,2,3,7,11,10627,221713] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h7 (consP h11 (consP h10627 (consP h221713 (nilP)))))))))) (by decide +kernel)

private theorem h7872310804897289 : Nat.Prime 7872310804897289 :=
  lucas_prime _ 3 [2,2,2,113,8708308412497] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h113 (consP h8708308412497 (nilP)))))) (by decide +kernel)

private theorem h72109 : Nat.Prime 72109 :=
  lucas_prime _ 2 [2,2,3,3,2003] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h2003 (nilP)))))) (by decide +kernel)

private theorem h1543 : Nat.Prime 1543 := trial_prime (by decide +kernel)
private theorem h10855381 : Nat.Prime 10855381 :=
  lucas_prime _ 2 [2,2,3,5,239,757] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h239 (consP h757 (nilP))))))) (by decide +kernel)

private theorem h66999411533 : Nat.Prime 66999411533 :=
  lucas_prime _ 2 [2,2,1543,10855381] (by decide) (by decide)
    (consP h2 (consP h2 (consP h1543 (consP h10855381 (nilP))))) (by decide +kernel)

private theorem h133998823067 : Nat.Prime 133998823067 :=
  lucas_prime _ 2 [2,66999411533] (by decide) (by decide)
    (consP h2 (consP h66999411533 (nilP))) (by decide +kernel)

private theorem h28659037679108606699 : Nat.Prime 28659037679108606699 :=
  lucas_prime _ 2 [2,1483,72109,133998823067] (by decide) (by decide)
    (consP h2 (consP h1483 (consP h72109 (consP h133998823067 (nilP))))) (by decide +kernel)

private theorem h12041 : Nat.Prime 12041 :=
  lucas_prime _ 3 [2,2,2,5,7,43] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h7 (consP h43 (nilP))))))) (by decide +kernel)

private theorem h24083 : Nat.Prime 24083 :=
  lucas_prime _ 2 [2,12041] (by decide) (by decide)
    (consP h2 (consP h12041 (nilP))) (by decide +kernel)

private theorem h110161 : Nat.Prime 110161 :=
  lucas_prime _ 22 [2,2,2,2,3,3,3,3,5,17] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h5 (consP h17 (nilP))))))))))) (by decide +kernel)

private theorem h13219321 : Nat.Prime 13219321 :=
  lucas_prime _ 7 [2,2,2,3,5,110161] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h110161 (nilP))))))) (by decide +kernel)

private theorem h1083984323 : Nat.Prime 1083984323 :=
  lucas_prime _ 2 [2,41,13219321] (by decide) (by decide)
    (consP h2 (consP h41 (consP h13219321 (nilP)))) (by decide +kernel)

private theorem h11695306313962433 : Nat.Prime 11695306313962433 :=
  lucas_prime _ 3 [2,2,2,2,2,2,7,24083,1083984323] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h7 (consP h24083 (consP h1083984323 (nilP)))))))))) (by decide +kernel)

private theorem h2409233100676261199 : Nat.Prime 2409233100676261199 :=
  lucas_prime _ 7 [2,103,11695306313962433] (by decide) (by decide)
    (consP h2 (consP h103 (consP h11695306313962433 (nilP)))) (by decide +kernel)

private theorem h8689 : Nat.Prime 8689 :=
  lucas_prime _ 13 [2,2,2,2,3,181] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h181 (nilP))))))) (by decide +kernel)

private theorem h7481 : Nat.Prime 7481 :=
  lucas_prime _ 6 [2,2,2,5,11,17] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h11 (consP h17 (nilP))))))) (by decide +kernel)

private theorem h20344319 : Nat.Prime 20344319 :=
  lucas_prime _ 7 [2,139,73181] (by decide) (by decide)
    (consP h2 (consP h139 (consP h73181 (nilP)))) (by decide +kernel)

private theorem h7914184222829 : Nat.Prime 7914184222829 :=
  lucas_prime _ 2 [2,2,13,7481,20344319] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h7481 (consP h20344319 (nilP)))))) (by decide +kernel)

private theorem h137532693424322363 : Nat.Prime 137532693424322363 :=
  lucas_prime _ 2 [2,8689,7914184222829] (by decide) (by decide)
    (consP h2 (consP h8689 (consP h7914184222829 (nilP)))) (by decide +kernel)

private theorem h11047 : Nat.Prime 11047 :=
  lucas_prime _ 3 [2,3,7,263] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h263 (nilP))))) (by decide +kernel)

private theorem h7193611 : Nat.Prime 7193611 :=
  lucas_prime _ 2 [2,3,3,3,3,5,83,107] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h5 (consP h83 (consP h107 (nilP))))))))) (by decide +kernel)

private theorem h43161667 : Nat.Prime 43161667 :=
  lucas_prime _ 2 [2,3,7193611] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7193611 (nilP)))) (by decide +kernel)

private theorem h239288281849 : Nat.Prime 239288281849 :=
  lucas_prime _ 13 [2,2,2,3,3,7,11,43161667] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h7 (consP h11 (consP h43161667 (nilP))))))))) (by decide +kernel)

private theorem h10573670598343613 : Nat.Prime 10573670598343613 :=
  lucas_prime _ 2 [2,2,11047,239288281849] (by decide) (by decide)
    (consP h2 (consP h2 (consP h11047 (consP h239288281849 (nilP))))) (by decide +kernel)

private theorem h1013 : Nat.Prime 1013 := trial_prime (by decide +kernel)
private theorem h26339 : Nat.Prime 26339 :=
  lucas_prime _ 2 [2,13,1013] (by decide) (by decide)
    (consP h2 (consP h13 (consP h1013 (nilP)))) (by decide +kernel)

private theorem h2455382154541 : Nat.Prime 2455382154541 :=
  lucas_prime _ 6 [2,2,3,5,7,53,73,373,4051] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h5 (consP h7 (consP h53 (consP h73 (consP h373 (consP h4051 (nilP)))))))))) (by decide +kernel)

private theorem h46693408230424798079 : Nat.Prime 46693408230424798079 :=
  lucas_prime _ 19 [2,19,19,26339,2455382154541] (by decide) (by decide)
    (consP h2 (consP h19 (consP h19 (consP h26339 (consP h2455382154541 (nilP)))))) (by decide +kernel)

private theorem h2789 : Nat.Prime 2789 := trial_prime (by decide +kernel)
private theorem h131307941 : Nat.Prime 131307941 :=
  lucas_prime _ 2 [2,2,5,29,31,67,109] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h29 (consP h31 (consP h67 (consP h109 (nilP)))))))) (by decide +kernel)

private theorem h262615883 : Nat.Prime 262615883 :=
  lucas_prime _ 2 [2,131307941] (by decide) (by decide)
    (consP h2 (consP h131307941 (nilP))) (by decide +kernel)

private theorem h3164122214007841 : Nat.Prime 3164122214007841 :=
  lucas_prime _ 13 [2,2,2,2,2,3,3,3,5,2789,262615883] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h5 (consP h2789 (consP h262615883 (nilP)))))))))))) (by decide +kernel)

private theorem h127286308425107427749 : Nat.Prime 127286308425107427749 :=
  lucas_prime _ 2 [2,2,89,113,3164122214007841] (by decide) (by decide)
    (consP h2 (consP h2 (consP h89 (consP h113 (consP h3164122214007841 (nilP)))))) (by decide +kernel)

private theorem h14011 : Nat.Prime 14011 :=
  lucas_prime _ 2 [2,3,5,467] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h467 (nilP))))) (by decide +kernel)

private theorem h140111 : Nat.Prime 140111 :=
  lucas_prime _ 11 [2,5,14011] (by decide) (by decide)
    (consP h2 (consP h5 (consP h14011 (nilP)))) (by decide +kernel)

private theorem h280223 : Nat.Prime 280223 :=
  lucas_prime _ 5 [2,140111] (by decide) (by decide)
    (consP h2 (consP h140111 (nilP))) (by decide +kernel)

private theorem h229081 : Nat.Prime 229081 :=
  lucas_prime _ 14 [2,2,2,3,5,23,83] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h23 (consP h83 (nilP)))))))) (by decide +kernel)

private theorem h35736637 : Nat.Prime 35736637 :=
  lucas_prime _ 5 [2,2,3,13,229081] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h13 (consP h229081 (nilP)))))) (by decide +kernel)

private theorem h65873589350475479 : Nat.Prime 65873589350475479 :=
  lucas_prime _ 11 [2,11,13,23,280223,35736637] (by decide) (by decide)
    (consP h2 (consP h11 (consP h13 (consP h23 (consP h280223 (consP h35736637 (nilP))))))) (by decide +kernel)

private theorem h4349 : Nat.Prime 4349 := trial_prime (by decide +kernel)
private theorem h8699 : Nat.Prime 8699 :=
  lucas_prime _ 2 [2,4349] (by decide) (by decide)
    (consP h2 (consP h4349 (nilP))) (by decide +kernel)

private theorem h78307 : Nat.Prime 78307 :=
  lucas_prime _ 2 [2,3,31,421] (by decide) (by decide)
    (consP h2 (consP h3 (consP h31 (consP h421 (nilP))))) (by decide +kernel)

private theorem h169913 : Nat.Prime 169913 :=
  lucas_prime _ 3 [2,2,2,67,317] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h67 (consP h317 (nilP)))))) (by decide +kernel)

private theorem h103937642394859283 : Nat.Prime 103937642394859283 :=
  lucas_prime _ 2 [2,449,8699,78307,169913] (by decide) (by decide)
    (consP h2 (consP h449 (consP h8699 (consP h78307 (consP h169913 (nilP)))))) (by decide +kernel)

private theorem h14741 : Nat.Prime 14741 :=
  lucas_prime _ 2 [2,2,5,11,67] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h11 (consP h67 (nilP)))))) (by decide +kernel)

private theorem h294821 : Nat.Prime 294821 :=
  lucas_prime _ 2 [2,2,5,14741] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h14741 (nilP))))) (by decide +kernel)

private theorem h284293 : Nat.Prime 284293 :=
  lucas_prime _ 2 [2,2,3,3,53,149] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h53 (consP h149 (nilP))))))) (by decide +kernel)

private theorem h6254447 : Nat.Prime 6254447 :=
  lucas_prime _ 5 [2,11,284293] (by decide) (by decide)
    (consP h2 (consP h11 (consP h284293 (nilP)))) (by decide +kernel)

private theorem h37526683 : Nat.Prime 37526683 :=
  lucas_prime _ 2 [2,3,6254447] (by decide) (by decide)
    (consP h2 (consP h3 (consP h6254447 (nilP)))) (by decide +kernel)

private theorem h375266831 : Nat.Prime 375266831 :=
  lucas_prime _ 7 [2,5,37526683] (by decide) (by decide)
    (consP h2 (consP h5 (consP h37526683 (nilP)))) (by decide +kernel)

private theorem h152457155402741879 : Nat.Prime 152457155402741879 :=
  lucas_prime _ 14 [2,13,53,294821,375266831] (by decide) (by decide)
    (consP h2 (consP h13 (consP h53 (consP h294821 (consP h375266831 (nilP)))))) (by decide +kernel)

private theorem h103643 : Nat.Prime 103643 :=
  lucas_prime _ 2 [2,7,11,673] (by decide) (by decide)
    (consP h2 (consP h7 (consP h11 (consP h673 (nilP))))) (by decide +kernel)

private theorem h3366031 : Nat.Prime 3366031 :=
  lucas_prime _ 6 [2,3,5,29,53,73] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h29 (consP h53 (consP h73 (nilP))))))) (by decide +kernel)

private theorem h727062697 : Nat.Prime 727062697 :=
  lucas_prime _ 10 [2,2,2,3,3,3,3366031] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h3366031 (nilP)))))))) (by decide +kernel)

private theorem h81986195506426049 : Nat.Prime 81986195506426049 :=
  lucas_prime _ 3 [2,2,2,2,2,2,17,103643,727062697] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h17 (consP h103643 (consP h727062697 (nilP)))))))))) (by decide +kernel)

private theorem h13241 : Nat.Prime 13241 :=
  lucas_prime _ 3 [2,2,2,5,331] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h5 (consP h331 (nilP)))))) (by decide +kernel)

private theorem h294551 : Nat.Prime 294551 :=
  lucas_prime _ 11 [2,5,5,43,137] (by decide) (by decide)
    (consP h2 (consP h5 (consP h5 (consP h43 (consP h137 (nilP)))))) (by decide +kernel)

private theorem h1883857 : Nat.Prime 1883857 :=
  lucas_prime _ 5 [2,2,2,2,3,13,3019] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h13 (consP h3019 (nilP)))))))) (by decide +kernel)

private theorem h29389297939295549 : Nat.Prime 29389297939295549 :=
  lucas_prime _ 2 [2,2,13241,294551,1883857] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13241 (consP h294551 (consP h1883857 (nilP)))))) (by decide +kernel)

private theorem h22817 : Nat.Prime 22817 :=
  lucas_prime _ 3 [2,2,2,2,2,23,31] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h23 (consP h31 (nilP)))))))) (by decide +kernel)

private theorem h4433587 : Nat.Prime 4433587 :=
  lucas_prime _ 3 [2,3,761,971] (by decide) (by decide)
    (consP h2 (consP h3 (consP h761 (consP h971 (nilP))))) (by decide +kernel)

private theorem h106406089 : Nat.Prime 106406089 :=
  lucas_prime _ 14 [2,2,2,3,4433587] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h4433587 (nilP)))))) (by decide +kernel)

private theorem h1915309603 : Nat.Prime 1915309603 :=
  lucas_prime _ 2 [2,3,3,106406089] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h106406089 (nilP))))) (by decide +kernel)

private theorem h486661231540945537 : Nat.Prime 486661231540945537 :=
  lucas_prime _ 5 [2,2,2,2,2,2,2,3,29,22817,1915309603] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h29 (consP h22817 (consP h1915309603 (nilP)))))))))))) (by decide +kernel)

private theorem h4091 : Nat.Prime 4091 := trial_prime (by decide +kernel)
private theorem h2405509 : Nat.Prime 2405509 :=
  lucas_prime _ 2 [2,2,3,7,7,4091] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h7 (consP h7 (consP h4091 (nilP))))))) (by decide +kernel)

private theorem h434501 : Nat.Prime 434501 :=
  lucas_prime _ 2 [2,2,5,5,5,11,79] (by decide) (by decide)
    (consP h2 (consP h2 (consP h5 (consP h5 (consP h5 (consP h11 (consP h79 (nilP)))))))) (by decide +kernel)

private theorem h42372537521 : Nat.Prime 42372537521 :=
  lucas_prime _ 3 [2,2,2,2,5,23,53,434501] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h23 (consP h53 (consP h434501 (nilP))))))))) (by decide +kernel)

private theorem h203855040719206379 : Nat.Prime 203855040719206379 :=
  lucas_prime _ 2 [2,2405509,42372537521] (by decide) (by decide)
    (consP h2 (consP h2405509 (consP h42372537521 (nilP)))) (by decide +kernel)

private theorem h1693 : Nat.Prime 1693 := trial_prime (by decide +kernel)
private theorem h2087 : Nat.Prime 2087 := trial_prime (by decide +kernel)
private theorem h1252201 : Nat.Prime 1252201 :=
  lucas_prime _ 21 [2,2,2,3,5,5,2087] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h5 (consP h2087 (nilP)))))))) (by decide +kernel)

private theorem h539343005917 : Nat.Prime 539343005917 :=
  lucas_prime _ 2 [2,2,3,11,13,251,1252201] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h11 (consP h13 (consP h251 (consP h1252201 (nilP)))))))) (by decide +kernel)

private theorem h3236058035503 : Nat.Prime 3236058035503 :=
  lucas_prime _ 3 [2,3,539343005917] (by decide) (by decide)
    (consP h2 (consP h3 (consP h539343005917 (nilP)))) (by decide +kernel)

private theorem h21914585016426317 : Nat.Prime 21914585016426317 :=
  lucas_prime _ 2 [2,2,1693,3236058035503] (by decide) (by decide)
    (consP h2 (consP h2 (consP h1693 (consP h3236058035503 (nilP))))) (by decide +kernel)

private theorem h8101 : Nat.Prime 8101 :=
  lucas_prime _ 6 [2,2,3,3,3,3,5,5] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h5 (consP h5 (nilP))))))))) (by decide +kernel)

private theorem h97213 : Nat.Prime 97213 :=
  lucas_prime _ 5 [2,2,3,8101] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h8101 (nilP))))) (by decide +kernel)

private theorem h2916391 : Nat.Prime 2916391 :=
  lucas_prime _ 3 [2,3,5,97213] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h97213 (nilP))))) (by decide +kernel)

private theorem h5393 : Nat.Prime 5393 :=
  lucas_prime _ 3 [2,2,2,2,337] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h337 (nilP)))))) (by decide +kernel)

private theorem h7895353 : Nat.Prime 7895353 :=
  lucas_prime _ 13 [2,2,2,3,61,5393] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h61 (consP h5393 (nilP))))))) (by decide +kernel)

private theorem h15703688645957687 : Nat.Prime 15703688645957687 :=
  lucas_prime _ 5 [2,11,31,2916391,7895353] (by decide) (by decide)
    (consP h2 (consP h11 (consP h31 (consP h2916391 (consP h7895353 (nilP)))))) (by decide +kernel)

private theorem h2039 : Nat.Prime 2039 := trial_prime (by decide +kernel)
private theorem h85639 : Nat.Prime 85639 :=
  lucas_prime _ 3 [2,3,7,2039] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h2039 (nilP))))) (by decide +kernel)

private theorem h1541503 : Nat.Prime 1541503 :=
  lucas_prime _ 3 [2,3,3,85639] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h85639 (nilP))))) (by decide +kernel)

private theorem h3164541396440321 : Nat.Prime 3164541396440321 :=
  lucas_prime _ 3 [2,2,2,2,2,2,2,2,5,13,107,1153,1541503] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h5 (consP h13 (consP h107 (consP h1153 (consP h1541503 (nilP)))))))))))))) (by decide +kernel)

private theorem h25316331171522569 : Nat.Prime 25316331171522569 :=
  lucas_prime _ 3 [2,2,2,3164541396440321] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3164541396440321 (nilP))))) (by decide +kernel)

private theorem h1236017 : Nat.Prime 1236017 :=
  lucas_prime _ 3 [2,2,2,2,67,1153] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h67 (consP h1153 (nilP))))))) (by decide +kernel)

private theorem h637784773 : Nat.Prime 637784773 :=
  lucas_prime _ 5 [2,2,3,43,1236017] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h43 (consP h1236017 (nilP)))))) (by decide +kernel)

private theorem h66601 : Nat.Prime 66601 :=
  lucas_prime _ 7 [2,2,2,3,3,5,5,37] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h5 (consP h37 (nilP))))))))) (by decide +kernel)

private theorem h1274609939 : Nat.Prime 1274609939 :=
  lucas_prime _ 6 [2,7,1367,66601] (by decide) (by decide)
    (consP h2 (consP h7 (consP h1367 (consP h66601 (nilP))))) (by decide +kernel)

private theorem h11380975348521223859 : Nat.Prime 11380975348521223859 :=
  lucas_prime _ 2 [2,7,637784773,1274609939] (by decide) (by decide)
    (consP h2 (consP h7 (consP h637784773 (consP h1274609939 (nilP))))) (by decide +kernel)

private theorem h1637 : Nat.Prime 1637 := trial_prime (by decide +kernel)
private theorem h23473 : Nat.Prime 23473 :=
  lucas_prime _ 5 [2,2,2,2,3,3,163] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h163 (nilP)))))))) (by decide +kernel)

private theorem h2112571 : Nat.Prime 2112571 :=
  lucas_prime _ 2 [2,3,3,5,23473] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h5 (consP h23473 (nilP)))))) (by decide +kernel)

private theorem h352201 : Nat.Prime 352201 :=
  lucas_prime _ 7 [2,2,2,3,5,5,587] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h5 (consP h587 (nilP)))))))) (by decide +kernel)

private theorem h4226413 : Nat.Prime 4226413 :=
  lucas_prime _ 2 [2,2,3,352201] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h352201 (nilP))))) (by decide +kernel)

private theorem h29232228338832503 : Nat.Prime 29232228338832503 :=
  lucas_prime _ 5 [2,1637,2112571,4226413] (by decide) (by decide)
    (consP h2 (consP h1637 (consP h2112571 (consP h4226413 (nilP))))) (by decide +kernel)

private theorem h17891 : Nat.Prime 17891 :=
  lucas_prime _ 2 [2,5,1789] (by decide) (by decide)
    (consP h2 (consP h5 (consP h1789 (nilP)))) (by decide +kernel)

private theorem h5045263 : Nat.Prime 5045263 :=
  lucas_prime _ 3 [2,3,47,17891] (by decide) (by decide)
    (consP h2 (consP h3 (consP h47 (consP h17891 (nilP))))) (by decide +kernel)

private theorem h32762599 : Nat.Prime 32762599 :=
  lucas_prime _ 6 [2,3,11,31,67,239] (by decide) (by decide)
    (consP h2 (consP h3 (consP h11 (consP h31 (consP h67 (consP h239 (nilP))))))) (by decide +kernel)

private theorem h31406226418522031 : Nat.Prime 31406226418522031 :=
  lucas_prime _ 19 [2,5,19,5045263,32762599] (by decide) (by decide)
    (consP h2 (consP h5 (consP h19 (consP h5045263 (consP h32762599 (nilP)))))) (by decide +kernel)

private theorem h6737 : Nat.Prime 6737 :=
  lucas_prime _ 3 [2,2,2,2,421] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h421 (nilP)))))) (by decide +kernel)

private theorem h17314091 : Nat.Prime 17314091 :=
  lucas_prime _ 2 [2,5,257,6737] (by decide) (by decide)
    (consP h2 (consP h5 (consP h257 (consP h6737 (nilP))))) (by decide +kernel)

private theorem h34628183 : Nat.Prime 34628183 :=
  lucas_prime _ 5 [2,17314091] (by decide) (by decide)
    (consP h2 (consP h17314091 (nilP))) (by decide +kernel)

private theorem h12490921 : Nat.Prime 12490921 :=
  lucas_prime _ 31 [2,2,2,3,3,5,13,17,157] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h5 (consP h13 (consP h17 (consP h157 (nilP)))))))))) (by decide +kernel)

private theorem h374727631 : Nat.Prime 374727631 :=
  lucas_prime _ 3 [2,3,5,12490921] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h12490921 (nilP))))) (by decide +kernel)

private theorem h337379561517036299 : Nat.Prime 337379561517036299 :=
  lucas_prime _ 2 [2,13,34628183,374727631] (by decide) (by decide)
    (consP h2 (consP h13 (consP h34628183 (consP h374727631 (nilP))))) (by decide +kernel)

private theorem h1993 : Nat.Prime 1993 := trial_prime (by decide +kernel)
private theorem h43319 : Nat.Prime 43319 :=
  lucas_prime _ 11 [2,11,11,179] (by decide) (by decide)
    (consP h2 (consP h11 (consP h11 (consP h179 (nilP))))) (by decide +kernel)

private theorem h2125996886497621279 : Nat.Prime 2125996886497621279 :=
  lucas_prime _ 3 [2,3,41,173,227,1993,2549,43319] (by decide) (by decide)
    (consP h2 (consP h3 (consP h41 (consP h173 (consP h227 (consP h1993 (consP h2549 (consP h43319 (nilP))))))))) (by decide +kernel)

private theorem h1051 : Nat.Prime 1051 := trial_prime (by decide +kernel)
private theorem h18919 : Nat.Prime 18919 :=
  lucas_prime _ 3 [2,3,3,1051] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h1051 (nilP))))) (by decide +kernel)

private theorem h3307 : Nat.Prime 3307 := trial_prime (by decide +kernel)
private theorem h4019 : Nat.Prime 4019 := trial_prime (by decide +kernel)
private theorem h8039 : Nat.Prime 8039 :=
  lucas_prime _ 11 [2,4019] (by decide) (by decide)
    (consP h2 (consP h4019 (nilP))) (by decide +kernel)

private theorem h850719137 : Nat.Prime 850719137 :=
  lucas_prime _ 3 [2,2,2,2,2,3307,8039] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3307 (consP h8039 (nilP)))))))) (by decide +kernel)

private theorem h54078377985754081 : Nat.Prime 54078377985754081 :=
  lucas_prime _ 13 [2,2,2,2,2,3,5,7,18919,850719137] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h5 (consP h7 (consP h18919 (consP h850719137 (nilP))))))))))) (by decide +kernel)

private theorem h10274891817293275391 : Nat.Prime 10274891817293275391 :=
  lucas_prime _ 13 [2,5,19,54078377985754081] (by decide) (by decide)
    (consP h2 (consP h5 (consP h19 (consP h54078377985754081 (nilP))))) (by decide +kernel)

private theorem h2377 : Nat.Prime 2377 := trial_prime (by decide +kernel)
private theorem h137867 : Nat.Prime 137867 :=
  lucas_prime _ 5 [2,29,2377] (by decide) (by decide)
    (consP h2 (consP h29 (consP h2377 (nilP)))) (by decide +kernel)

private theorem h614129 : Nat.Prime 614129 :=
  lucas_prime _ 3 [2,2,2,2,131,293] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h131 (consP h293 (nilP))))))) (by decide +kernel)

private theorem h41914051 : Nat.Prime 41914051 :=
  lucas_prime _ 10 [2,3,5,5,23,12149] (by decide) (by decide)
    (consP h2 (consP h3 (consP h5 (consP h5 (consP h23 (consP h12149 (nilP))))))) (by decide +kernel)

private theorem h78073248416146873847 : Nat.Prime 78073248416146873847 :=
  lucas_prime _ 5 [2,11,137867,614129,41914051] (by decide) (by decide)
    (consP h2 (consP h11 (consP h137867 (consP h614129 (consP h41914051 (nilP)))))) (by decide +kernel)

private theorem h37747 : Nat.Prime 37747 :=
  lucas_prime _ 3 [2,3,3,3,3,233] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h3 (consP h233 (nilP))))))) (by decide +kernel)

private theorem h911 : Nat.Prime 911 := trial_prime (by decide +kernel)
private theorem h83813 : Nat.Prime 83813 :=
  lucas_prime _ 2 [2,2,23,911] (by decide) (by decide)
    (consP h2 (consP h2 (consP h23 (consP h911 (nilP))))) (by decide +kernel)

private theorem h49952549 : Nat.Prime 49952549 :=
  lucas_prime _ 2 [2,2,149,83813] (by decide) (by decide)
    (consP h2 (consP h2 (consP h149 (consP h83813 (nilP))))) (by decide +kernel)

private theorem h2019482571197857679 : Nat.Prime 2019482571197857679 :=
  lucas_prime _ 7 [2,11,89,547,37747,49952549] (by decide) (by decide)
    (consP h2 (consP h11 (consP h89 (consP h547 (consP h37747 (consP h49952549 (nilP))))))) (by decide +kernel)

private theorem h1999 : Nat.Prime 1999 := trial_prime (by decide +kernel)
private theorem h19991 : Nat.Prime 19991 :=
  lucas_prime _ 11 [2,5,1999] (by decide) (by decide)
    (consP h2 (consP h5 (consP h1999 (nilP)))) (by decide +kernel)

private theorem h39983 : Nat.Prime 39983 :=
  lucas_prime _ 5 [2,19991] (by decide) (by decide)
    (consP h2 (consP h19991 (nilP))) (by decide +kernel)

private theorem h1679287 : Nat.Prime 1679287 :=
  lucas_prime _ 3 [2,3,7,39983] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h39983 (nilP))))) (by decide +kernel)

private theorem h197371 : Nat.Prime 197371 :=
  lucas_prime _ 2 [2,3,3,3,5,17,43] (by decide) (by decide)
    (consP h2 (consP h3 (consP h3 (consP h3 (consP h5 (consP h17 (consP h43 (nilP)))))))) (by decide +kernel)

private theorem h10263293 : Nat.Prime 10263293 :=
  lucas_prime _ 2 [2,2,13,197371] (by decide) (by decide)
    (consP h2 (consP h2 (consP h13 (consP h197371 (nilP))))) (by decide +kernel)

private theorem h3709974753843684479 : Nat.Prime 3709974753843684479 :=
  lucas_prime _ 29 [2,43,2503,1679287,10263293] (by decide) (by decide)
    (consP h2 (consP h43 (consP h2503 (consP h1679287 (consP h10263293 (nilP)))))) (by decide +kernel)

private theorem h2677 : Nat.Prime 2677 := trial_prime (by decide +kernel)
private theorem h10709 : Nat.Prime 10709 :=
  lucas_prime _ 2 [2,2,2677] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2677 (nilP)))) (by decide +kernel)

private theorem h8087003 : Nat.Prime 8087003 :=
  lucas_prime _ 2 [2,7,11,17,3089] (by decide) (by decide)
    (consP h2 (consP h7 (consP h11 (consP h17 (consP h3089 (nilP)))))) (by decide +kernel)

private theorem h517229776527901499 : Nat.Prime 517229776527901499 :=
  lucas_prime _ 2 [2,281,10627,10709,8087003] (by decide) (by decide)
    (consP h2 (consP h281 (consP h10627 (consP h10709 (consP h8087003 (nilP)))))) (by decide +kernel)

private theorem h6763 : Nat.Prime 6763 :=
  lucas_prime _ 2 [2,3,7,7,23] (by decide) (by decide)
    (consP h2 (consP h3 (consP h7 (consP h7 (consP h23 (nilP)))))) (by decide +kernel)

private theorem h335957 : Nat.Prime 335957 :=
  lucas_prime _ 2 [2,2,47,1787] (by decide) (by decide)
    (consP h2 (consP h2 (consP h47 (consP h1787 (nilP))))) (by decide +kernel)

private theorem h2473 : Nat.Prime 2473 := trial_prime (by decide +kernel)
private theorem h36469 : Nat.Prime 36469 :=
  lucas_prime _ 2 [2,2,3,3,1013] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3 (consP h3 (consP h1013 (nilP)))))) (by decide +kernel)

private theorem h901878371 : Nat.Prime 901878371 :=
  lucas_prime _ 2 [2,5,2473,36469] (by decide) (by decide)
    (consP h2 (consP h5 (consP h2473 (consP h36469 (nilP))))) (by decide +kernel)

private theorem h45081020067717388943 : Nat.Prime 45081020067717388943 :=
  lucas_prime _ 5 [2,11,6763,335957,901878371] (by decide) (by decide)
    (consP h2 (consP h11 (consP h6763 (consP h335957 (consP h901878371 (nilP)))))) (by decide +kernel)

private theorem h683 : Nat.Prime 683 := trial_prime (by decide +kernel)
private theorem h787 : Nat.Prime 787 := trial_prime (by decide +kernel)
private theorem h2137 : Nat.Prime 2137 := trial_prime (by decide +kernel)
private theorem h1463421348299 : Nat.Prime 1463421348299 :=
  lucas_prime _ 2 [2,7,7,13,683,787,2137] (by decide) (by decide)
    (consP h2 (consP h7 (consP h7 (consP h13 (consP h683 (consP h787 (consP h2137 (nilP)))))))) (by decide +kernel)

private theorem h210732674155057 : Nat.Prime 210732674155057 :=
  lucas_prime _ 5 [2,2,2,2,3,3,1463421348299] (by decide) (by decide)
    (consP h2 (consP h2 (consP h2 (consP h2 (consP h3 (consP h3 (consP h1463421348299 (nilP)))))))) (by decide +kernel)

private theorem h2681362545948945269 : Nat.Prime 2681362545948945269 :=
  lucas_prime _ 2 [2,2,3181,210732674155057] (by decide) (by decide)
    (consP h2 (consP h2 (consP h3181 (consP h210732674155057 (nilP))))) (by decide +kernel)

private def packed : ℕ := 0xe1a09100e1e150f09030317030203090c04070908072722030a152103230b03030c010c14030305230c05200e03021c0a0d06070607090d0708120e04030518020318121004071511032628040605091306040b126201080309030d07130c0203050c09021f04050808050b072302040217090a020304030c0207151a01100c062e0e0a01120c1a0401040c0a0b0305090605152b070507110e09030f03140f0c081202140a040e010d060403050c0e04010d1206020803050a04071701020809060b010705290b07030312020e120c0306030c100714010b040407010a041907040726010310030304070611050305020203031204100a02030905030703021e070406030202020a05040304030203070303010a02030101030301010104010402020101010102010201010000

private def witness (n : ℕ) := (packed >>> (8*n)) % 256
private def value (n : ℕ) := xinv.toNat / bb ^ n % bb
private def target (n : ℕ) := 2 * value (witness n) * value n - 1

private def test (n q : ℕ) := decide (0 < witness n ∧ witness n < n ∧ target n = q)

private theorem block (start len : ℕ) (qs : List ℕ) (hp : ∀ q ∈ qs, Nat.Prime q)
    (hc : (List.range' start len).all (fun n => qs.any (test n)) = true) :
    ∀ n : ℕ, start ≤ n → n < start + len → 0 < witness n ∧ witness n < n ∧ (target n).Prime := by
  intro n h₁ h₂
  obtain ⟨q,hq,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc n (by rw [List.mem_range'_1]; omega))
  obtain ⟨hk,hn,he⟩ := of_decide_eq_true h
  exact ⟨hk, hn, he.symm ▸ hp q hq⟩

private theorem b0 : ∀ n : ℕ, 2 ≤ n → n < 17 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 2 15 [3, 5, 19, 13, 43, 29, 43, 59, 83, 223, 307, 1009, 269, 1759, 461] (consP h3 (consP h5 (consP h19 (consP h13 (consP h43 (consP h29 (consP h43 (consP h59 (consP h83 (consP h223 (consP h307 (consP h1009 (consP h269 (consP h1759 (consP h461 (nilP)))))))))))))))) (by decide +kernel)
private theorem b15 : ∀ n : ℕ, 17 ≤ n → n < 32 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 17 15 [593, 769, 2939, 3761, 1583, 2003, 7529, 6299, 164471, 4871, 18059, 22307, 136949, 33623, 27367] (consP h593 (consP h769 (consP h2939 (consP h3761 (consP h1583 (consP h2003 (consP h7529 (consP h6299 (consP h164471 (consP h4871 (consP h18059 (consP h22307 (consP h136949 (consP h33623 (consP h27367 (nilP)))))))))))))))) (by decide +kernel)
private theorem b30 : ∀ n : ℕ, 32 ≤ n → n < 47 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 32 15 [50093, 101429, 73859, 148829, 251677, 1817507, 104059, 124739, 149351, 267497, 1169827, 632609, 2255249, 999013871, 422231] (consP h50093 (consP h101429 (consP h73859 (consP h148829 (consP h251677 (consP h1817507 (consP h104059 (consP h124739 (consP h149351 (consP h267497 (consP h1169827 (consP h632609 (consP h2255249 (consP h999013871 (consP h422231 (nilP)))))))))))))))) (by decide +kernel)
private theorem b45 : ∀ n : ℕ, 47 ≤ n → n < 62 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 47 15 [748523, 4418189, 1041149, 2859163, 14396579, 1689533, 1319723, 32437019, 208489511, 5268229, 472898579, 4291319, 4990919, 3865867, 4486019] (consP h748523 (consP h4418189 (consP h1041149 (consP h2859163 (consP h14396579 (consP h1689533 (consP h1319723 (consP h32437019 (consP h208489511 (consP h5268229 (consP h472898579 (consP h4291319 (consP h4990919 (consP h3865867 (consP h4486019 (nilP)))))))))))))))) (by decide +kernel)
private theorem b60 : ∀ n : ℕ, 62 ≤ n → n < 77 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 62 15 [18202183, 9032993, 24382819, 1195459451, 51117439, 80390669, 30877349, 21326069, 24527807, 2170108709, 32356697, 12371377, 368866684999, 243547919, 92890909] (consP h18202183 (consP h9032993 (consP h24382819 (consP h1195459451 (consP h51117439 (consP h80390669 (consP h30877349 (consP h21326069 (consP h24527807 (consP h2170108709 (consP h32356697 (consP h12371377 (consP h368866684999 (consP h243547919 (consP h92890909 (nilP)))))))))))))))) (by decide +kernel)
private theorem b75 : ∀ n : ℕ, 77 ≤ n → n < 92 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 77 15 [318595889, 47509554223, 138486499, 1326903983, 36008653, 615187649, 233384689, 265436599, 3378743983, 68525923, 48765141941, 1323243269, 23098117349, 8721662641, 384674153] (consP h318595889 (consP h47509554223 (consP h138486499 (consP h1326903983 (consP h36008653 (consP h615187649 (consP h233384689 (consP h265436599 (consP h3378743983 (consP h68525923 (consP h48765141941 (consP h1323243269 (consP h23098117349 (consP h8721662641 (consP h384674153 (nilP)))))))))))))))) (by decide +kernel)
private theorem b90 : ∀ n : ℕ, 92 ≤ n → n < 107 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 92 15 [1595743753, 492061061, 14271136879, 80581592629, 31890862079, 532923719, 115652564719, 1015379249, 1143415751, 6434433779, 27021722447, 24186183875699, 4267219109, 10269771269, 768552671] (consP h1595743753 (consP h492061061 (consP h14271136879 (consP h80581592629 (consP h31890862079 (consP h532923719 (consP h115652564719 (consP h1015379249 (consP h1143415751 (consP h6434433779 (consP h27021722447 (consP h24186183875699 (consP h4267219109 (consP h10269771269 (consP h768552671 (nilP)))))))))))))))) (by decide +kernel)
private theorem b105 : ∀ n : ℕ, 107 ≤ n → n < 122 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 107 15 [48288731567, 10637062567, 32516774399, 26715204823, 2719612811, 1522004311, 2136955336279, 28561519949, 10641444509, 99868292831, 18587941063, 8892444857, 72761421259, 7377398239, 45235257121] (consP h48288731567 (consP h10637062567 (consP h32516774399 (consP h26715204823 (consP h2719612811 (consP h1522004311 (consP h2136955336279 (consP h28561519949 (consP h10641444509 (consP h99868292831 (consP h18587941063 (consP h8892444857 (consP h72761421259 (consP h7377398239 (consP h45235257121 (nilP)))))))))))))))) (by decide +kernel)
private theorem b120 : ∀ n : ℕ, 122 ≤ n → n < 137 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 122 15 [1764317102239, 515572324681, 5683880999, 31631273519, 950190126839, 602735101429, 60915100399, 29011631219, 53713153999, 131219869087, 1337407839577, 14693259023, 2200240987649, 90358360759, 841308861119] (consP h1764317102239 (consP h515572324681 (consP h5683880999 (consP h31631273519 (consP h950190126839 (consP h602735101429 (consP h60915100399 (consP h29011631219 (consP h53713153999 (consP h131219869087 (consP h1337407839577 (consP h14693259023 (consP h2200240987649 (consP h90358360759 (consP h841308861119 (nilP)))))))))))))))) (by decide +kernel)
private theorem b135 : ∀ n : ℕ, 137 ≤ n → n < 152 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 137 15 [13916446850063, 49169367323, 10480431419149, 662898637939, 2567286138031, 6490983248639, 25570292377277, 135243926669, 8767918019167, 165102315593, 1823320318679, 9058343264189, 21994248988799, 1225597059389, 630848744147] (consP h13916446850063 (consP h49169367323 (consP h10480431419149 (consP h662898637939 (consP h2567286138031 (consP h6490983248639 (consP h25570292377277 (consP h135243926669 (consP h8767918019167 (consP h165102315593 (consP h1823320318679 (consP h9058343264189 (consP h21994248988799 (consP h1225597059389 (consP h630848744147 (nilP)))))))))))))))) (by decide +kernel)
private theorem b150 : ∀ n : ℕ, 152 ≤ n → n < 167 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 152 15 [1490588652629, 6929652492385127, 95604970475519, 930904549357, 1611109362697, 4837857886139, 1242524903227, 585976371329, 12033073860191, 9925361747867, 20006741314097, 1427989959299, 313838950589, 1723898002549, 922439255604887] (consP h1490588652629 (consP h6929652492385127 (consP h95604970475519 (consP h930904549357 (consP h1611109362697 (consP h4837857886139 (consP h1242524903227 (consP h585976371329 (consP h12033073860191 (consP h9925361747867 (consP h20006741314097 (consP h1427989959299 (consP h313838950589 (consP h1723898002549 (consP h922439255604887 (nilP)))))))))))))))) (by decide +kernel)
private theorem b165 : ∀ n : ℕ, 167 ≤ n → n < 182 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 167 15 [32015124695707, 175717644218269, 500877850229, 23080563838919, 81373896552959, 69772887896298107, 7971190917689, 61157261511499, 201042856397459, 953431714579, 2543748329582039, 905575343357519, 18775402593599, 2739829563743, 115419059414273] (consP h32015124695707 (consP h175717644218269 (consP h500877850229 (consP h23080563838919 (consP h81373896552959 (consP h69772887896298107 (consP h7971190917689 (consP h61157261511499 (consP h201042856397459 (consP h953431714579 (consP h2543748329582039 (consP h905575343357519 (consP h18775402593599 (consP h2739829563743 (consP h115419059414273 (nilP)))))))))))))))) (by decide +kernel)
private theorem b180 : ∀ n : ℕ, 182 ≤ n → n < 197 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 182 15 [4919261449937, 8966848175269, 5882777282579, 4287295097347, 98400346159331, 76800662536079, 3509837781383209, 6109094398499, 16677274040929, 7282804402607, 59153282906501057, 65058813164069, 264994547086639, 36131762981621, 123841123454003] (consP h4919261449937 (consP h8966848175269 (consP h5882777282579 (consP h4287295097347 (consP h98400346159331 (consP h76800662536079 (consP h3509837781383209 (consP h6109094398499 (consP h16677274040929 (consP h7282804402607 (consP h59153282906501057 (consP h65058813164069 (consP h264994547086639 (consP h36131762981621 (consP h123841123454003 (nilP)))))))))))))))) (by decide +kernel)
private theorem b195 : ∀ n : ℕ, 197 ≤ n → n < 212 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 197 15 [135028514655319, 46835123771771, 36460724321249, 54366518718145391, 17313454634587, 282874013164979, 790667614347841, 78261236444929, 36511523155559, 26491950832159, 1109853622799459, 7683843101614259, 255857439071249, 1873570720221709, 60510395314601] (consP h135028514655319 (consP h46835123771771 (consP h36460724321249 (consP h54366518718145391 (consP h17313454634587 (consP h282874013164979 (consP h790667614347841 (consP h78261236444929 (consP h36511523155559 (consP h26491950832159 (consP h1109853622799459 (consP h7683843101614259 (consP h255857439071249 (consP h1873570720221709 (consP h60510395314601 (nilP)))))))))))))))) (by decide +kernel)
private theorem b210 : ∀ n : ℕ, 212 ≤ n → n < 227 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 212 15 [657822432315539, 71500087417667, 569804220739379, 28141091398573, 4591602451999838062831, 12783230543093779, 2019156441867151, 195738561611449, 467462138206073, 22600633750372019, 1501552425606659, 380133724958609, 648000098718499, 319463906961569, 2587010101260428843] (consP h657822432315539 (consP h71500087417667 (consP h569804220739379 (consP h28141091398573 (consP h4591602451999838062831 (consP h12783230543093779 (consP h2019156441867151 (consP h195738561611449 (consP h467462138206073 (consP h22600633750372019 (consP h1501552425606659 (consP h380133724958609 (consP h648000098718499 (consP h319463906961569 (consP h2587010101260428843 (nilP)))))))))))))))) (by decide +kernel)
private theorem b225 : ∀ n : ℕ, 227 ≤ n → n < 242 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 227 15 [1954305780301117099, 244308381764171, 26214963321247469, 75756763757537279, 1554601555161359, 561381486709469, 28092434572507997, 50705721197111749, 224608184371994849, 463175355981071, 334244415703483, 284876044956773549, 1370081071850189, 635293480336397, 1145408845530379] (consP h1954305780301117099 (consP h244308381764171 (consP h26214963321247469 (consP h75756763757537279 (consP h1554601555161359 (consP h561381486709469 (consP h28092434572507997 (consP h50705721197111749 (consP h224608184371994849 (consP h463175355981071 (consP h334244415703483 (consP h284876044956773549 (consP h1370081071850189 (consP h635293480336397 (consP h1145408845530379 (nilP)))))))))))))))) (by decide +kernel)
private theorem b240 : ∀ n : ℕ, 242 ≤ n → n < 257 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 242 15 [33449879630859929, 103163259695563759, 6374178469843579, 4698552375838379, 34197937923093907, 10978433391241559, 5931795500450159, 4700012236053749, 6923806630940429, 5484411925708297, 54385005653020957, 24421064464953407, 2334100847356360939, 1355417056994719, 2194497401224691] (consP h33449879630859929 (consP h103163259695563759 (consP h6374178469843579 (consP h4698552375838379 (consP h34197937923093907 (consP h10978433391241559 (consP h5931795500450159 (consP h4700012236053749 (consP h6923806630940429 (consP h5484411925708297 (consP h54385005653020957 (consP h24421064464953407 (consP h2334100847356360939 (consP h1355417056994719 (consP h2194497401224691 (nilP)))))))))))))))) (by decide +kernel)
private theorem b255 : ∀ n : ℕ, 257 ≤ n → n < 272 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 257 15 [106575392696946389, 7112230643467426487, 6433640506281449, 76344257953170283, 15916328562537655493, 8073417449260351, 3731024499057689, 4022688738361019, 906342235927726487, 119973796952573717, 1679223460733627, 139333056680719439, 5849006219667749, 6301184939586701, 126698712441123871] (consP h106575392696946389 (consP h7112230643467426487 (consP h6433640506281449 (consP h76344257953170283 (consP h15916328562537655493 (consP h8073417449260351 (consP h3731024499057689 (consP h4022688738361019 (consP h906342235927726487 (consP h119973796952573717 (consP h1679223460733627 (consP h139333056680719439 (consP h5849006219667749 (consP h6301184939586701 (consP h126698712441123871 (nilP)))))))))))))))) (by decide +kernel)
private theorem b270 : ∀ n : ℕ, 272 ≤ n → n < 287 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 272 15 [36266130897466416077, 7872310804897289, 28659037679108606699, 2409233100676261199, 137532693424322363, 10573670598343613, 46693408230424798079, 127286308425107427749, 65873589350475479, 103937642394859283, 152457155402741879, 81986195506426049, 29389297939295549, 486661231540945537, 203855040719206379] (consP h36266130897466416077 (consP h7872310804897289 (consP h28659037679108606699 (consP h2409233100676261199 (consP h137532693424322363 (consP h10573670598343613 (consP h46693408230424798079 (consP h127286308425107427749 (consP h65873589350475479 (consP h103937642394859283 (consP h152457155402741879 (consP h81986195506426049 (consP h29389297939295549 (consP h486661231540945537 (consP h203855040719206379 (nilP)))))))))))))))) (by decide +kernel)
private theorem b285 : ∀ n : ℕ, 287 ≤ n → n < 302 → 0 < witness n ∧ witness n < n ∧ (target n).Prime :=
  block 287 15 [21914585016426317, 15703688645957687, 25316331171522569, 11380975348521223859, 29232228338832503, 31406226418522031, 337379561517036299, 2125996886497621279, 10274891817293275391, 78073248416146873847, 2019482571197857679, 3709974753843684479, 517229776527901499, 45081020067717388943, 2681362545948945269] (consP h21914585016426317 (consP h15703688645957687 (consP h25316331171522569 (consP h11380975348521223859 (consP h29232228338832503 (consP h31406226418522031 (consP h337379561517036299 (consP h2125996886497621279 (consP h10274891817293275391 (consP h78073248416146873847 (consP h2019482571197857679 (consP h3709974753843684479 (consP h517229776527901499 (consP h45081020067717388943 (consP h2681362545948945269 (nilP)))))))))))))))) (by decide +kernel)

private theorem verified (n : ℕ) (lo : 1 < n) (hi : n ≤ 301) :
    0 < witness n ∧ witness n < n ∧ (target n).Prime := by
  by_cases h0 : n < 17
  · exact b0 n (by omega) h0
  by_cases h15 : n < 32
  · exact b15 n (by omega) h15
  by_cases h30 : n < 47
  · exact b30 n (by omega) h30
  by_cases h45 : n < 62
  · exact b45 n (by omega) h45
  by_cases h60 : n < 77
  · exact b60 n (by omega) h60
  by_cases h75 : n < 92
  · exact b75 n (by omega) h75
  by_cases h90 : n < 107
  · exact b90 n (by omega) h90
  by_cases h105 : n < 122
  · exact b105 n (by omega) h105
  by_cases h120 : n < 137
  · exact b120 n (by omega) h120
  by_cases h135 : n < 152
  · exact b135 n (by omega) h135
  by_cases h150 : n < 167
  · exact b150 n (by omega) h150
  by_cases h165 : n < 182
  · exact b165 n (by omega) h165
  by_cases h180 : n < 197
  · exact b180 n (by omega) h180
  by_cases h195 : n < 212
  · exact b195 n (by omega) h195
  by_cases h210 : n < 227
  · exact b210 n (by omega) h210
  by_cases h225 : n < 242
  · exact b225 n (by omega) h225
  by_cases h240 : n < 257
  · exact b240 n (by omega) h240
  by_cases h255 : n < 272
  · exact b255 n (by omega) h255
  by_cases h270 : n < 287
  · exact b270 n (by omega) h270
  exact b285 n (by omega) (by omega)

end PartitionPrimes

open PartitionPrimes OMA.S_oeis_a238393

theorem OMA.solution : OMA.R_oeis_a238393_R1_H3_R1.H1 := by
  intro n lo hi
  obtain ⟨hk,hn,hp⟩ := verified n lo hi
  refine ⟨witness n, hk, hn, ?_⟩
  rw [digit n (by omega), digit (witness n) (by omega)]
  exact hp
