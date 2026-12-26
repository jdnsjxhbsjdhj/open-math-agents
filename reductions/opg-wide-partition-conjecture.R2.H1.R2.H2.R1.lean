import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R2
import Mathlib

-- Reduction opg-wide-partition-conjecture.R2.H1.R2.H2.R1 of step opg-wide-partition-conjecture.R2.H1.R2.H2

/-!
# Refinement of `opg-wide-partition-conjecture.R2.H1.R2.H2`: Daugherty's gcd-block family and the clean two-value family

`R2.H1.R2.H2` states that every wide partition with at least two distinct part sizes each occurring
at least twice is Latin.

This reduction unconditionally discharges two infinite families inside `R2.H1.R2.H2`:
1. **Daugherty et al. Theorem 3.4 (`gcd ≥ max_mult` block family, arbitrary number of distinct part sizes `q`)**:
   Whenever there exists `d ≥ 2` such that every part `p ∈ lam.parts` is divisible by `d` and occurs
   at most `d` times (`lam.parts.count p ≤ d`), the partition is Latin via the explicit descending-block
   tableau `T i j = (rowLen m i - d * (j / d + 1)) + ((copyIdx m i + j) % d) + 1` (without even needing
   `IsWide`).
2. **Clean two-value family `(a^r, b^s)` (`2 ≤ r`, `2 ≤ s`, `b < a`, `b + r + s - 1 ≤ a`)**:
   Discharged via the explicit cyclic-shift tableau
   `T i j = if i < r then (j + s + i) % a + 1 else (j + (i - r)) % b + 1`,
   using `s ≤ b` derived from `IsWide` on the subpartition `replicate s b`.

The two residual hypotheses are disjoint and strictly weaker than `R2.H1.R2.H2`:
* `H1`: tight two-value wide partitions `(a^r, b^s)` (`a < b + r + s - 1`) outside the gcd-block family;
* `H2`: wide partitions with two distinct doubled sizes and at least three distinct part sizes (`q ≥ 3`)
  outside the gcd-block family.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1

open OMA.S_opg_wide_partition_conjecture

/-! ## Elementary facts about `sortedParts` and `rowLen` -/

private lemma sortedParts_mem (m : Multiset ℕ) (p : ℕ) : p ∈ sortedParts m ↔ p ∈ m :=
  Multiset.mem_sort (· ≥ ·)

private lemma sortedParts_count (m : Multiset ℕ) (p : ℕ) :
    (sortedParts m).count p = m.count p := by
  have h := Multiset.coe_count p (m.sort (· ≥ ·))
  rw [Multiset.sort_eq] at h
  simpa [sortedParts] using h.symm

private lemma lt_length_of_rowLen_pos {m : Multiset ℕ} {i : ℕ} (h : 0 < rowLen m i) :
    i < (sortedParts m).length := by
  by_contra hcon
  rw [show rowLen m i = 0 from List.getD_eq_default _ 0 (by omega)] at h
  exact lt_irrefl 0 h

private lemma rowLen_eq_getElem {m : Multiset ℕ} {i : ℕ} (hi : i < (sortedParts m).length) :
    rowLen m i = (sortedParts m)[i] :=
  List.getD_eq_getElem _ 0 hi

private lemma rowLen_mem_of_pos {m : Multiset ℕ} {i : ℕ} (h : 0 < rowLen m i) :
    rowLen m i ∈ m := by
  have hi := lt_length_of_rowLen_pos h
  rw [rowLen_eq_getElem hi]
  exact (sortedParts_mem m _).mp (List.getElem_mem hi)

/-! ## Part 1: Daugherty's gcd-block family (`∃ d ≥ 2, ∀ p ∈ m, d ∣ p ∧ m.count p ≤ d`) -/

private def copyIdx (m : Multiset ℕ) (i : ℕ) : ℕ :=
  ((sortedParts m).take i).count (rowLen m i)

private def blockFill (m : Multiset ℕ) (d i j : ℕ) : ℕ :=
  (rowLen m i - d * (j / d + 1)) + ((copyIdx m i + j) % d) + 1

private lemma copyIdx_lt_count {m : Multiset ℕ} {i : ℕ} (hi : i < (sortedParts m).length) :
    copyIdx m i < m.count (rowLen m i) := by
  rw [copyIdx, ← sortedParts_count]
  have hsplit : sortedParts m = (sortedParts m).take i ++ (sortedParts m).drop i :=
    (List.take_append_drop i (sortedParts m)).symm
  have hdrop : (sortedParts m).drop i = (sortedParts m)[i] :: (sortedParts m).drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hcnt : (sortedParts m).count (rowLen m i) =
      ((sortedParts m).take i).count (rowLen m i) +
      ((sortedParts m).drop i).count (rowLen m i) := by
    conv_lhs => rw [hsplit]
    exact List.count_append
  have hdrop_cnt : ((sortedParts m).drop i).count (rowLen m i) =
      ((sortedParts m).drop (i + 1)).count (rowLen m i) + 1 := by
    rw [hdrop, List.count_cons, rowLen_eq_getElem hi]
    simp
  omega

private lemma copyIdx_lt_of_lt {m : Multiset ℕ} {i i' : ℕ} (hii' : i < i')
    (hi' : i' < (sortedParts m).length) (heq : rowLen m i = rowLen m i') :
    copyIdx m i < copyIdx m i' := by
  rw [copyIdx, copyIdx, ← heq]
  have hi : i < (sortedParts m).length := Nat.lt_trans hii' hi'
  have htake : (sortedParts m).take i' =
      (sortedParts m).take i ++ ((sortedParts m).drop i).take (i' - i) := by
    rw [← List.take_add, Nat.add_sub_cancel' (Nat.le_of_lt hii')]
  have hdrop : (sortedParts m).drop i = (sortedParts m)[i] :: (sortedParts m).drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  obtain ⟨k, hk⟩ : ∃ k, i' - i = k + 1 := ⟨i' - i - 1, by omega⟩
  have htake_drop : ((sortedParts m).drop i).take (i' - i) =
      (sortedParts m)[i] :: ((sortedParts m).drop (i + 1)).take k := by
    rw [hk, hdrop, List.take_succ_cons]
  rw [htake, List.count_append, htake_drop, List.count_cons, rowLen_eq_getElem hi]
  simp

private lemma copyIdx_ne_of_ne {m : Multiset ℕ} {i i' : ℕ} (hii' : i ≠ i')
    (hi : i < (sortedParts m).length) (hi' : i' < (sortedParts m).length)
    (heq : rowLen m i = rowLen m i') :
    copyIdx m i ≠ copyIdx m i' := by
  rcases Nat.lt_or_gt_of_ne hii' with h | h
  · exact Nat.ne_of_lt (copyIdx_lt_of_lt h hi' heq)
  · exact Nat.ne_of_gt (copyIdx_lt_of_lt h hi heq.symm)

private lemma mod_add_cancel {a b c d : ℕ} (ha : a < d) (hb : b < d)
    (h : (a + c) % d = (b + c) % d) : a = b := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have h1 : (a + c) % d = (a + c % d) % d := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (b + c) % d = (b + c % d) % d := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  rw [h1, h2] at h
  have hc : c % d < d := Nat.mod_lt c hd
  by_cases ha' : a + c % d < d <;> by_cases hb' : b + c % d < d
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod (by omega : d ≤ b + c % d),
        Nat.mod_eq_of_lt (by omega : b + c % d - d < d)] at h; omega
  · rw [Nat.mod_eq_of_lt hb', Nat.mod_eq_sub_mod (by omega : d ≤ a + c % d),
        Nat.mod_eq_of_lt (by omega : a + c % d - d < d)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega : d ≤ a + c % d),
        Nat.mod_eq_of_lt (by omega : a + c % d - d < d),
        Nat.mod_eq_sub_mod (by omega : d ≤ b + c % d),
        Nat.mod_eq_of_lt (by omega : b + c % d - d < d)] at h; omega

private lemma isLatin_of_gcd_ge_maxMult {m : Multiset ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hdvd : ∀ p ∈ m, d ∣ p) (hcnt : ∀ p ∈ m, m.count p ≤ d) :
    IsLatin m := by
  refine ⟨blockFill m d, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · intro j hj
      have hmem : rowLen m i ∈ m := rowLen_mem_of_pos (by omega)
      obtain ⟨q, hq⟩ := hdvd _ hmem
      have hjd : j / d < q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [hq] at hj; linarith
      have hmul : d * (j / d + 1) ≤ rowLen m i := by
        rw [hq]; nlinarith
      have hge_d : d ≤ d * (j / d + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos _)
      have hmod : (copyIdx m i + j) % d < d := Nat.mod_lt _ (by omega)
      simp only [Finset.mem_Icc, blockFill]
      omega
    · intro j hj j' hj' heq
      simp only [Set.mem_Iio] at hj hj'
      simp only [blockFill] at heq
      have hmem : rowLen m i ∈ m := rowLen_mem_of_pos (by omega)
      obtain ⟨q, hq⟩ := hdvd _ hmem
      have hjd : j / d < q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hq] at hj; linarith
      have hjd' : j' / d < q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hq] at hj'; linarith
      have hsub1 : rowLen m i - d * (j / d + 1) = d * (q - (j / d + 1)) := by
        rw [hq]; zify [show j / d + 1 ≤ q by omega, show d * (j / d + 1) ≤ d * q by nlinarith]; ring
      have hsub2 : rowLen m i - d * (j' / d + 1) = d * (q - (j' / d + 1)) := by
        rw [hq]; zify [show j' / d + 1 ≤ q by omega, show d * (j' / d + 1) ≤ d * q by nlinarith]; ring
      have hval : d * (q - (j / d + 1)) + (copyIdx m i + j) % d =
          d * (q - (j' / d + 1)) + (copyIdx m i + j') % d := by
        omega
      have hm1 : (copyIdx m i + j) % d < d := Nat.mod_lt _ (by omega)
      have hm2 : (copyIdx m i + j') % d < d := Nat.mod_lt _ (by omega)
      have hqeq : q - (j / d + 1) = q - (j' / d + 1) := by
        have hdiv := congrArg (· / d) hval
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt hm1, Nat.div_eq_of_lt hm2] at hdiv
        omega
      have hdiv_eq : j / d = j' / d := by omega
      have hmod_eq : (copyIdx m i + j) % d = (copyIdx m i + j') % d := by
        rw [hqeq] at hval; omega
      have hmod_j : j % d = j' % d := by
        have h1 : (j % d + copyIdx m i) % d = (j' % d + copyIdx m i) % d := by
          simpa [Nat.add_comm, Nat.add_mod] using hmod_eq
        exact mod_add_cancel (Nat.mod_lt j (by omega)) (Nat.mod_lt j' (by omega)) h1
      calc j = d * (j / d) + j % d := (Nat.div_add_mod j d).symm
        _ = d * (j' / d) + j' % d := by rw [hdiv_eq, hmod_j]
        _ = j' := Nat.div_add_mod j' d
  · intro i i' j hii' hj hj' heq
    simp only [blockFill] at heq
    have hmem : rowLen m i ∈ m := rowLen_mem_of_pos (by omega)
    have hmem' : rowLen m i' ∈ m := rowLen_mem_of_pos (by omega)
    obtain ⟨q, hq⟩ := hdvd _ hmem
    obtain ⟨q', hq'⟩ := hdvd _ hmem'
    have hjd : j / d < q := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hq] at hj; linarith
    have hjd' : j / d < q' := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hq'] at hj'; linarith
    have hsub1 : rowLen m i - d * (j / d + 1) = d * (q - (j / d + 1)) := by
      rw [hq]; zify [show j / d + 1 ≤ q by omega, show d * (j / d + 1) ≤ d * q by nlinarith]; ring
    have hsub2 : rowLen m i' - d * (j / d + 1) = d * (q' - (j / d + 1)) := by
      rw [hq']; zify [show j / d + 1 ≤ q' by omega, show d * (j / d + 1) ≤ d * q' by nlinarith]; ring
    have hval : d * (q - (j / d + 1)) + (copyIdx m i + j) % d =
        d * (q' - (j / d + 1)) + (copyIdx m i' + j) % d := by
      omega
    have hm1 : (copyIdx m i + j) % d < d := Nat.mod_lt _ (by omega)
    have hm2 : (copyIdx m i' + j) % d < d := Nat.mod_lt _ (by omega)
    have hqeq : q - (j / d + 1) = q' - (j / d + 1) := by
      have hdiv := congrArg (· / d) hval
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt hm1, Nat.div_eq_of_lt hm2] at hdiv
      omega
    have hqq' : q = q' := by omega
    have hlen_eq : rowLen m i = rowLen m i' := by rw [hq, hq', hqq']
    have hmod_eq : (copyIdx m i + j) % d = (copyIdx m i' + j) % d := by
      rw [hqeq] at hval; omega
    have hi_len := lt_length_of_rowLen_pos (by omega : 0 < rowLen m i)
    have hi'_len := lt_length_of_rowLen_pos (by omega : 0 < rowLen m i')
    have hc1 : copyIdx m i < d := Nat.lt_of_lt_of_le (copyIdx_lt_count hi_len) (hcnt _ hmem)
    have hc2 : copyIdx m i' < d := Nat.lt_of_lt_of_le (copyIdx_lt_count hi'_len) (hcnt _ hmem')
    have hceq := mod_add_cancel hc1 hc2 hmod_eq
    exact copyIdx_ne_of_ne hii' hi_len hi'_len hlen_eq hceq

/-! ## Part 2: Clean two-value wide family `(a^r, b^s)` with `b + r + s - 1 ≤ a` -/

private def twoValFill (r s a b i j : ℕ) : ℕ :=
  if i < r then (j + s + i) % a + 1 else (j + (i - r)) % b + 1

private lemma sortedParts_ab {a b r s : ℕ} (hba : b < a) :
    sortedParts (Multiset.replicate r a + Multiset.replicate s b) =
      List.replicate r a ++ List.replicate s b := by
  have hperm : List.Perm (sortedParts (Multiset.replicate r a + Multiset.replicate s b))
      (List.replicate r a ++ List.replicate s b) := by
    rw [← Multiset.coe_eq_coe]
    simp only [sortedParts, Multiset.sort_eq]
    rw [← Multiset.coe_add]
    rfl
  have hpair1 : (sortedParts (Multiset.replicate r a + Multiset.replicate s b)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ (· ≥ ·)
  have hpair2 : (List.replicate r a ++ List.replicate s b).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro x hx y hy
      rw [List.mem_replicate] at hx hy
      omega
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpair1 hpair2

private lemma rowLen_ab {a b r s : ℕ} (hba : b < a) (i : ℕ) :
    rowLen (Multiset.replicate r a + Multiset.replicate s b) i =
      if i < r then a else if i < r + s then b else 0 := by
  simp only [rowLen, sortedParts_ab hba]
  split_ifs with h1 h2
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    rw [List.getElem_append_right (by simp; omega)]
    simp
  · exact List.getD_eq_default _ 0 (by simp; omega)

private lemma sup_replicate {b s : ℕ} (hs : 1 ≤ s) : (Multiset.replicate s b).sup = b := by
  cases s with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Multiset.replicate_succ, Multiset.sup_cons, ih (by omega), max_self]

private lemma le_of_isWide_replicate {m : Multiset ℕ} {b s : ℕ} (hb : 0 < b) (hs : 1 ≤ s)
    (hsub : Multiset.replicate s b ≤ m) (hw : IsWide m) : s ≤ b := by
  have hdom := hw (Multiset.replicate s b) hsub 1
  have hsort : sortedParts (Multiset.replicate s b) = List.replicate s b := by
    have hperm : List.Perm (sortedParts (Multiset.replicate s b)) (List.replicate s b) := by
      rw [← Multiset.coe_eq_coe]
      simp only [sortedParts, Multiset.sort_eq]
      rfl
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
      (Multiset.pairwise_sort _ (· ≥ ·))
      (List.pairwise_replicate.mpr (Or.inr le_rfl))
  have hsup : (Multiset.replicate s b).sup = b := sup_replicate hs
  have hconj : conjugate (Multiset.replicate s b) = List.replicate b s := by
    simp only [conjugate, hsup]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      rw [show Multiset.replicate s b = ↑(List.replicate s b) from rfl,
          Multiset.coe_countP, List.countP_replicate]
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1]
  rw [hsort, hconj] at hdom
  have ht1 : (List.replicate s b).take 1 = [b] := by
    cases s with | zero => omega | succ k => simp [List.replicate_succ]
  have ht2 : (List.replicate b s).take 1 = [s] := by
    cases b with | zero => omega | succ k => simp [List.replicate_succ]
  rw [ht1, ht2] at hdom
  simpa using hdom

private lemma eq_replicate_add_replicate_of_two_vals {m : Multiset ℕ} {a b : ℕ}
    (hne : a ≠ b) (hmem : ∀ p ∈ m, p = a ∨ p = b) :
    m = Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hxa : x = a
  · subst hxa
    have hba : b ≠ x := hne.symm
    simp [hba]
  · by_cases hxb : x = b
    · subst hxb
      simp [hne]
    · have hnot : x ∉ m := fun hx => by rcases hmem x hx with rfl | rfl <;> contradiction
      have hax : a ≠ x := Ne.symm hxa
      have hbx : b ≠ x := Ne.symm hxb
      simp [Multiset.count_eq_zero.mpr hnot, hax, hbx]

private lemma isLatin_of_twoValClean {a b r s : ℕ}
    (_hr : 2 ≤ r) (hs : 2 ≤ s) (hsb : s ≤ b) (hba : b < a) (hgap : b + r + s - 1 ≤ a) :
    IsLatin (Multiset.replicate r a + Multiset.replicate s b) := by
  refine ⟨twoValFill r s a b, ?_, ?_⟩
  · intro i
    rw [rowLen_ab hba i]
    split_ifs with h1 h2
    · refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_Icc, twoValFill, h1, ↓reduceIte]
        have := Nat.mod_lt (j + s + i) (by omega : 0 < a)
        omega
      · intro j hj j' hj' heq
        simp only [Set.mem_Iio] at hj hj'
        simp only [twoValFill, h1, ↓reduceIte] at heq
        have hmod : (j + (s + i)) % a = (j' + (s + i)) % a := by
          have : (j + s + i) % a = (j' + s + i) % a := by omega
          simpa [Nat.add_assoc] using this
        exact mod_add_cancel hj hj' hmod
    · refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_Icc, twoValFill, h1, ↓reduceIte]
        have := Nat.mod_lt (j + (i - r)) (by omega : 0 < b)
        omega
      · intro j hj j' hj' heq
        simp only [Set.mem_Iio] at hj hj'
        simp only [twoValFill, h1, ↓reduceIte] at heq
        have hmod : (j + (i - r)) % b = (j' + (i - r)) % b := by omega
        exact mod_add_cancel hj hj' hmod
    · exact ⟨fun j hj => by omega, fun j hj => by simp at hj⟩
  · intro i i' j hii' hj hj' heq
    rw [rowLen_ab hba i] at hj
    rw [rowLen_ab hba i'] at hj'
    by_cases hi : i < r <;> by_cases hi' : i' < r
    · simp only [hi, hi', ↓reduceIte] at hj hj'
      simp only [twoValFill, hi, hi', ↓reduceIte] at heq
      have hmod : (i + (j + s)) % a = (i' + (j + s)) % a := by
        have : (j + s + i) % a = (j + s + i') % a := by omega
        simpa [Nat.add_comm, Nat.add_assoc] using this
      exact hii' (mod_add_cancel (by omega) (by omega) hmod)
    · simp only [hi, hi', ↓reduceIte] at hj hj'
      have hi'rs : i' < r + s := by split_ifs at hj' <;> omega
      simp only [hi'rs, ↓reduceIte] at hj'
      simp only [twoValFill, hi, hi', ↓reduceIte] at heq
      have hlt : j + s + i < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at heq
      have hmodb : (j + (i' - r)) % b < j + s := by
        by_cases hjb : j + (i' - r) < b
        · rw [Nat.mod_eq_of_lt hjb]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      omega
    · simp only [hi, hi', ↓reduceIte] at hj hj'
      have hirs : i < r + s := by split_ifs at hj <;> omega
      simp only [hirs, ↓reduceIte] at hj
      simp only [twoValFill, hi, hi', ↓reduceIte] at heq
      have hlt : j + s + i' < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at heq
      have hmodb : (j + (i - r)) % b < j + s := by
        by_cases hjb : j + (i - r) < b
        · rw [Nat.mod_eq_of_lt hjb]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      omega
    · simp only [hi, hi', ↓reduceIte] at hj hj'
      have hirs : i < r + s := by split_ifs at hj <;> omega
      have hi'rs : i' < r + s := by split_ifs at hj' <;> omega
      simp only [hirs, hi'rs, ↓reduceIte] at hj hj'
      simp only [twoValFill, hi, hi', ↓reduceIte] at heq
      have hmod : ((i - r) + j) % b = ((i' - r) + j) % b := by
        have : (j + (i - r)) % b = (j + (i' - r)) % b := by omega
        simpa [Nat.add_comm] using this
      have hsub := mod_add_cancel (by omega : i - r < b) (by omega : i' - r < b) hmod
      omega

/-- Residual 1: tight two-value wide partitions `(a^r, b^s)` (`a < b + r + s - 1`) not covered by
Daugherty's gcd-block theorem (`∃ d ≥ 2, ∀ p ∈ lam.parts, d ∣ p ∧ lam.parts.count p ≤ d`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (¬ ∃ d : ℕ, 2 ≤ d ∧ ∀ p ∈ lam.parts, d ∣ p ∧ lam.parts.count p ≤ d) →
    (∃ a b r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ b < a ∧
      lam.parts = Multiset.replicate r a + Multiset.replicate s b ∧
      a < b + r + s - 1) →
    IsWide lam.parts → IsLatin lam.parts

/-- Residual 2: wide partitions with two distinct doubled sizes and at least three distinct part
sizes (`q ≥ 3`), not covered by Daugherty's gcd-block theorem. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (¬ ∃ d : ℕ, 2 ≤ d ∧ ∀ p ∈ lam.parts, d ∣ p ∧ lam.parts.count p ≤ d) →
    (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b) →
    (∃ c ∈ lam.parts, ∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b ∧
      c ≠ a ∧ c ≠ b) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H1_R2.H2 := by
  intro h1 h2 n lam ⟨a, b, hne, ha, hb⟩ hw
  by_cases hgcd : ∃ d : ℕ, 2 ≤ d ∧ ∀ p ∈ lam.parts, d ∣ p ∧ lam.parts.count p ≤ d
  · obtain ⟨d, hd2, hd⟩ := hgcd
    exact isLatin_of_gcd_ge_maxMult (by omega) (fun p hp => (hd p hp).1) (fun p hp => (hd p hp).2)
  · by_cases h3 : ∃ c ∈ lam.parts, c ≠ a ∧ c ≠ b
    · obtain ⟨c, hc, hca, hcb⟩ := h3
      exact h2 n lam hgcd ⟨a, b, hne, ha, hb⟩ ⟨c, hc, a, b, hne, ha, hb, hca, hcb⟩ hw
    · push Not at h3
      have hmem : ∀ p ∈ lam.parts, p = a ∨ p = b := fun p hp => by
        by_contra h
        push Not at h
        exact h.2 (h3 p hp h.1)
      rcases Nat.lt_or_gt_of_ne hne with hab | hba
      · have hdecomp := eq_replicate_add_replicate_of_two_vals hne.symm
          (fun p hp => (hmem p hp).symm)
        set r := lam.parts.count b
        set s := lam.parts.count a
        have ha_mem : a ∈ lam.parts := Multiset.count_pos.mp (by omega)
        have ha_pos : 0 < a := lam.parts_pos ha_mem
        have hsub : Multiset.replicate s a ≤ lam.parts := by
          rw [hdecomp]; exact le_add_of_nonneg_left (Multiset.zero_le _)
        have hsa : s ≤ a := le_of_isWide_replicate ha_pos (by omega) hsub hw
        by_cases hgap : a + r + s - 1 ≤ b
        · rw [hdecomp]
          exact isLatin_of_twoValClean hb ha hsa hab hgap
        · exact h1 n lam hgcd ⟨b, a, r, s, hb, ha, hab, hdecomp, by omega⟩ hw
      · have hdecomp := eq_replicate_add_replicate_of_two_vals hne hmem
        set r := lam.parts.count a
        set s := lam.parts.count b
        have hb_mem : b ∈ lam.parts := Multiset.count_pos.mp (by omega)
        have hb_pos : 0 < b := lam.parts_pos hb_mem
        have hsub : Multiset.replicate s b ≤ lam.parts := by
          rw [hdecomp]; exact le_add_of_nonneg_left (Multiset.zero_le _)
        have hsb : s ≤ b := le_of_isWide_replicate hb_pos (by omega) hsub hw
        by_cases hgap : b + r + s - 1 ≤ a
        · rw [hdecomp]
          exact isLatin_of_twoValClean ha hb hsb hba hgap
        · exact h1 n lam hgcd ⟨a, b, r, s, ha, hb, hba, hdecomp, by omega⟩ hw

end OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1
