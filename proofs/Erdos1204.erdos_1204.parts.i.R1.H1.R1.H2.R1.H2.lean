import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1_H2_R1

/-! Interval estimates for signed prime products. -/

open Filter Finset
open scoped Classical

private def blockSum (t l q : ℕ) (s : Finset ℕ) : ℚ :=
  ∑ a ∈ range l, if q ∣ t+a then
    ∏ p ∈ s, (if p ∣ t+a then 1 - (p : ℚ) else 1) else 0

private theorem baseBound (t l q : ℕ) (hq : 0 < q) :
    |(q : ℚ) * blockSum t l q ∅ - l| ≤ q := by
  let b := q+t-1
  let f := fun i : ℕ => if q ∣ i+1 then (1 : ℚ) else 0
  have pref (n : ℕ) : ∑ i ∈ range n, f i = ((n / q : ℕ) : ℚ) := by
    simp [f, Nat.card_multiples]
  have e : blockSum t l q ∅ = (( (b+l) / q : ℕ) : ℚ) - ((b / q : ℕ) : ℚ) := by
    rw [← pref, ← pref, sum_range_add, add_sub_cancel_left]
    unfold blockSum
    apply sum_congr rfl
    intro a _
    simp [f, show b+a+1 = q+(t+a) by unfold b; omega, Nat.dvd_add_self_left]
  have bounds (n : ℕ) : ((n / q : ℕ) : ℚ) * q ≤ n ∧
      (n : ℚ) < ((n / q : ℕ) : ℚ) * q + q := by
    constructor
    · exact_mod_cast Nat.div_mul_le_self n q
    · exact_mod_cast (Nat.lt_div_mul_add (a := n) hq)
  rw [e, abs_le]
  have h := bounds (b+l)
  push_cast at h
  constructor <;> linarith [bounds b]

private theorem blockBound (t l n : ℕ) (s : Finset ℕ) (q : ℕ)
    (hq : 0 < q) (hp : ∀ p ∈ s, Nat.Prime p ∧ p.Coprime q)
    (hn : q * ∏ p ∈ s, p ≤ n) :
    |(q : ℚ) * blockSum t l q s - (if s = ∅ then (l : ℚ) else 0)| ≤
      n * (2 : ℚ)^s.card := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    simp at hn
    simpa using (baseBound t l q hq).trans (show (q : ℚ) ≤ n by exact_mod_cast hn)
  | @insert p s hps ih =>
    obtain ⟨pr, cp⟩ := hp p (mem_insert_self _ _)
    have rest (r : ℕ) (hr : r ∈ s) := hp r (mem_insert_of_mem hr)
    rw [prod_insert hps, ← mul_assoc] at hn
    have A := ih q hq rest ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right q pr.pos)).trans hn)
    have B := ih (q*p) (Nat.mul_pos hq pr.pos) (by
      intro r hr
      exact ⟨(rest r hr).1, Nat.coprime_mul_iff_right.mpr ⟨(rest r hr).2,
        (Nat.coprime_primes (rest r hr).1 pr).mpr (by rintro rfl; contradiction)⟩⟩) hn
    have e : blockSum t l q (insert p s) =
        blockSum t l q s - p * blockSum t l (q*p) s := by
      unfold blockSum
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      have hd : q*p ∣ t+a ↔ q ∣ t+a ∧ p ∣ t+a :=
        ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
          fun h => cp.symm.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      rw [prod_insert hps]
      simp only [hd]
      by_cases hq' : q ∣ t+a <;> by_cases hp' : p ∣ t+a <;> simp [hq', hp']; ring
    rw [e, if_neg (insert_nonempty _ _).ne_empty, card_insert_of_notMem hps, pow_succ]
    rw [abs_le] at A B ⊢
    push_cast at B
    constructor <;> linarith

private def Hsum (n : ℕ) : ℚ := ∑ i ∈ range n, (1 : ℚ) / (i+1)

private theorem totalBound (n : ℕ) :
    ∑ i ∈ range n, (2 : ℚ) ^ (i+1).primeFactors.card ≤ n * Hsum n := by
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, if j+1 ∣ i+1 then (1 : ℚ) else 0 := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      rw [← card_powerset]
      let f := fun s : Finset ℕ => (∏ p ∈ s, p) - 1
      have dv (s : Finset ℕ) (hs : s ∈ (i+1).primeFactors.powerset) :
          (∏ p ∈ s, p) ∣ i+1 :=
        dvd_trans (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs))
          (Nat.prod_primeFactors_dvd _)
      have eq (s : Finset ℕ) (hs : s ∈ (i+1).primeFactors.powerset) :
          f s + 1 = ∏ p ∈ s, p :=
        Nat.sub_add_cancel (Nat.pos_of_dvd_of_pos (dv s hs) (by omega))
      have inv (s : Finset ℕ) (hs : s ∈ (i+1).primeFactors.powerset) :
          (f s + 1).primeFactors = s := by
        rw [eq s hs]
        exact Nat.primeFactors_prod fun p hp =>
          (Nat.mem_primeFactors.mp (mem_powerset.mp hs hp)).1
      apply card_le_card_of_injOn f
      · intro s hs
        apply mem_filter.mpr
        rw [mem_range, ← Nat.succ_le_iff, Nat.succ_eq_add_one, eq s hs]
        exact ⟨(Nat.le_of_dvd (by omega) (dv s hs)).trans (mem_range.mp hi), dv s hs⟩
      · intro s hs u hu he
        exact (inv s hs).symm.trans (by rw [he, inv u hu])
    _ ≤ _ := by
      unfold Hsum
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.card_multiples]
      simpa [div_eq_mul_inv] using (Nat.cast_div_le (α := ℚ) (m := n) (n := j+1))

private theorem oneBound (t l i : ℕ) :
    (1 : ℚ) / (i+1) * blockSum t l 1 (i+1).primeFactors ≤
      (if i = 0 then (l : ℚ) else 0) + 2 ^ (i+1).primeFactors.card := by
  have h := (abs_le.mp (blockBound t l (i+1) (i+1).primeFactors 1 (by decide)
    (fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1, Nat.coprime_one_right _⟩)
    (by rw [one_mul]; exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)))).2
  simp [Nat.primeFactors_eq_empty] at h
  rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℚ) < i+1)]
  by_cases hi : i = 0
  · subst i
    simpa [add_comm] using h
  · simp [hi] at h ⊢
    exact h

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1_H2_R1.H2 := by
  intro d
  filter_upwards [eventually_ge_atTop (16*(d+1))] with k hk
  intro m t
  let n := k / (16*(d+1))
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have hnk : n ≤ k := Nat.div_le_self _ _
  have hm (a b : ℕ) (hab : a ≤ b) : Hsum a ≤ Hsum b :=
    sum_le_sum_of_subset_of_nonneg (range_mono hab) (by intros; positivity)
  have h1 : 1 ≤ Hsum k := by
    simpa [Hsum] using hm 1 k (hn.trans hnk)
  have hcut : (n : ℚ) * (16*(d+1)) ≤ k := by
    exact_mod_cast Nat.div_mul_le_self k (16*(d+1))
  have hscale : 16*((d : ℚ)+1) ≤ k := by exact_mod_cast hk
  have err := mul_le_mul_of_nonneg_right hcut (show 0 ≤ Hsum k by linarith)
  have err' := mul_le_mul_of_nonneg_left (hm n k hnk)
    (show 0 ≤ (n : ℚ) * (16*(d+1)) by positivity)
  have small := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℚ) k)
  have hs := sum_le_sum (s := range n) (fun i _ => oneBound t (m+1) i)
  rw [sum_add_distrib, sum_ite_eq' _ 0, if_pos (mem_range.mpr hn)] at hs
  have hb := hs.trans (add_le_add_right (totalBound n) _)
  have he : Icc 0 m = range (m+1) := by ext; simp
  rw [he, sum_comm]
  simp_rw [← mul_sum]
  simp only [blockSum, one_dvd, if_true] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℚ) ≤ 4*(d+1))).trans ?_
  change 4*((d : ℚ)+1) * (↑(m+1) + (n : ℚ)*Hsum n) ≤ 4*((d : ℚ)+1)*m + k*Hsum k
  push_cast
  linarith only [err, err', small, hscale, Nat.cast_nonneg (α := ℚ) k]
