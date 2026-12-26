import OMAReductions.R_Erdos50_erdos_50_R1_H1_R1_H1_R1
/-! Periodic approximation of the distribution of the totient ratio. -/
open Set Filter Topology
namespace PhiTruncation
private lemma phi_product (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

private lemma gap : ∀ s : Finset ℕ, 1 - ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hle (q : ℕ) : (q : ℝ)⁻¹ ≤ 1 := by
      by_cases hq : q = 0
      · simp [hq]
      · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq
        simpa [one_div] using (one_div_le_one_div_of_le (by norm_num) hq')
    have hprod : (∏ q ∈ s, (1 - (q : ℝ)⁻¹)) ≤ 1 :=
      Finset.prod_le_one (fun q _ => sub_nonneg.mpr (hle q)) (fun q _ => sub_le_self _ (by positivity))
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (p : ℝ)⁻¹ by positivity)
    nlinarith only [ih, h]

private lemma reciprocal_square_tail {m N : ℕ} (hm : m ≤ N) (hm0 : m ≠ 0) :
    (∑ p ∈ Finset.Ico (m + 1) (N + 1), (p : ℝ)⁻¹ ^ 2) ≤ (m : ℝ)⁻¹ := by
  let u (p : ℕ) := -((p - 1 : ℕ) : ℝ)⁻¹
  calc
    _ ≤ ∑ p ∈ Finset.Ico (m + 1) (N + 1), (u (p + 1) - u p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h1 : 0 < p - 1 := by have := (Finset.mem_Ico.mp hp).1; omega
      have h1' : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast h1
      have h2 : (0 : ℝ) < p := by have := (Finset.mem_Ico.mp hp).1; exact_mod_cast (by omega : 0 < p)
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      simp only [u, Nat.add_sub_cancel, hcast]
      rw [inv_pow, ← one_div]
      apply (div_le_iff₀ (sq_pos_of_pos h2)).mpr
      have hpos : 0 < (p : ℝ) - 1 := by linarith
      field_simp [hpos.ne', h2.ne']
      nlinarith
    _ = (m : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      rw [Finset.sum_Ico_sub (f := u) (Nat.succ_le_succ hm)]
      simp [u, sub_eq_add_neg, add_comm]
    _ ≤ _ := sub_le_self _ (by positivity)

private lemma finite_large_divisor_average {m N : ℕ} (hm : m ≤ N) (hm0 : m ≠ 0) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n ≠ 0),
      ∑ p ∈ Finset.Ico (m + 1) (N + 1), if p ∣ n then (p : ℝ)⁻¹ else 0)
      ≤ (N : ℝ) * (m : ℝ)⁻¹ := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ Finset.Ico (m + 1) (N + 1), ((N / p : ℕ) : ℝ) * (p : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter,
        Nat.card_multiples']
    _ ≤ ∑ p ∈ Finset.Ico (m + 1) (N + 1), (N : ℝ) * (p : ℝ)⁻¹ ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      calc
        _ ≤ ((N : ℝ) / p) * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_tail hm hm0) (by positivity)

private lemma one_sub_inv_nonneg (p : ℕ) : 0 ≤ 1 - (p : ℝ)⁻¹ := by
  by_cases hp : p = 0
  · simp [hp]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp'
  simpa [one_div, sub_nonneg] using h

private lemma partialDensity_count (A : Set ℕ) [DecidablePred (· ∈ A)] (b : ℕ) :
    A.partialDensity Set.univ b =
      (((Finset.range b).filter (fun n => n ∈ A)).card : ℝ) / b := by
  classical
  have hs : A ∩ Set.Iio b = ((Finset.range b).filter (fun n => n ∈ A) : Set ℕ) := by
    ext n
    simp [and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hs,
    Set.ncard_coe_finset, Nat.ncard_Iio]

private lemma compare {m N n : ℕ} (hn : n ≠ 0) (hlt : n < N) :
    let d := n.gcd m.factorial
    (n.totient : ℝ) / n ≤ (d.totient : ℝ) / d ∧
    (d.totient : ℝ) / d - (n.totient : ℝ) / n ≤
      ∑ p ∈ Finset.Ico (m+1) (N+1), if p ∣ n then (p : ℝ)⁻¹ else 0 := by
  intro d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)
  let S := n.primeFactors \ d.primeFactors
  have sub : d.primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono (Nat.gcd_dvd_left ..) hn
  have hs : S ⊆ Finset.Ico (m+1) (N+1) := by
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    have gt : m < p := lt_of_not_ge fun le => h' (Nat.mem_primeFactors.mpr
      ⟨pr, Nat.dvd_gcd dv (Nat.dvd_factorial pr.pos le), hd.ne'⟩)
    exact Finset.mem_Ico.mpr ⟨gt, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dv).trans_lt
      (by omega)⟩
  let P := fun s : Finset ℕ => ∏ p ∈ s, (1 - (p : ℝ)⁻¹)
  have ub (s : Finset ℕ) : P s ≤ 1 :=
    Finset.prod_le_one (fun p _ => one_sub_inv_nonneg p) (fun p _ => sub_le_self _ (by positivity))
  have lb : 0 ≤ P d.primeFactors := Finset.prod_nonneg fun p _ => one_sub_inv_nonneg p
  rw [phi_product, phi_product, mul_div_cancel_left₀ _ (by exact_mod_cast hn),
    mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne'),
    ← Finset.prod_sdiff sub]
  change P S * P d.primeFactors ≤ P d.primeFactors ∧ P d.primeFactors - P S * P d.primeFactors ≤ _
  refine ⟨mul_le_of_le_one_left lb (ub S), ?_⟩
  calc
    _ = (1 - P S) * P d.primeFactors := by ring
    _ ≤ 1 - P S := mul_le_of_le_one_right (sub_nonneg.mpr (ub S)) (ub _)
    _ ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := gap S
    _ = ∑ p ∈ S, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
      exact Finset.sum_congr rfl fun p hp =>
        (if_pos (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).2.1).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by split_ifs <;> positivity

private lemma period (Q k : ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ Finset.range (k*Q), a (n.gcd Q)) =
      k * ∑ n ∈ Finset.range Q, a (n.gcd Q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.gcd_mul_right_add_left]

private def A (c : ℝ) := {n : ℕ | (n.totient : ℝ) < c * n}

private noncomputable def B (Q : ℕ) (c : ℝ) (N : ℕ) :=
  (Finset.range N).filter fun n => ((n.gcd Q).totient : ℝ) < c * (n.gcd Q)

private lemma periodic_count (Q k : ℕ) (c : ℝ) :
    ((B Q c (k*Q)).card : ℝ) = k * ((B Q c Q).card : ℝ) := by
  simpa [B, ← Finset.sum_filter] using
    period Q k (fun d => if (d.totient : ℝ) < c * d then (1 : ℝ) else 0)

private lemma bounds (m N : ℕ) (e c : ℝ) (he : 0 < e)
    (hm : 1 ≤ (m : ℝ) * e ^ 2) (hN : m ≤ N) :
    (A (c-e)).partialDensity univ N ≤ ((B m.factorial c N).card : ℝ) / N + e ∧
    ((B m.factorial c N).card : ℝ) / N ≤ (A c).partialDensity univ N + 1 / N := by
  classical
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let T := B m.factorial c N
  let C := fun t => (Finset.range N).filter fun n => n ∈ A t
  let W := fun n : ℕ => ∑ p ∈ Finset.Ico (m+1) (N+1), if p ∣ n then (p : ℝ)⁻¹ else 0
  have aux (n : ℕ) (hn : n < N) (hn0 : n ≠ 0) :
      (n ∈ T → n ∈ C c) ∧ (n ∈ C (c-e) → n ∉ T → e ≤ W n) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hd : (0 : ℝ) < n.gcd m.factorial := by
      exact_mod_cast Nat.gcd_pos_of_pos_left m.factorial (Nat.pos_of_ne_zero hn0)
    obtain ⟨u,v⟩ := compare (m := m) hn0 hn
    simp only [T, B, C, A, Finset.mem_filter, Finset.mem_range, hn, true_and,
      Set.mem_setOf_eq, ← div_lt_iff₀ hn', ← div_lt_iff₀ hd, not_lt]
    constructor
    · exact fun h => u.trans_lt h
    · intro h g
      unfold W
      linarith only [v,h,g]
  rw [partialDensity_count, partialDensity_count]
  constructor
  · let D := C (c-e) \ T
    have hd (n : ℕ) (hn : n ∈ D) : n < N ∧ n ≠ 0 ∧ e ≤ W n := by
      obtain ⟨h,g⟩ := Finset.mem_sdiff.mp hn
      have lt := Finset.mem_range.mp (Finset.mem_filter.mp h).1
      have nz : n ≠ 0 := by rintro rfl; have z := (Finset.mem_filter.mp h).2; simp [A] at z
      exact ⟨lt,nz,(aux n lt nz).2 h g⟩
    have cost : (D.card : ℝ) * e ≤ N * (m : ℝ)⁻¹ := by
      calc
        _ = ∑ _n ∈ D, e := by simp
        _ ≤ ∑ n ∈ D, W n := Finset.sum_le_sum fun n h => (hd n h).2.2
        _ ≤ _ := by
          refine le_trans ?_ (finite_large_divisor_average hN hm0)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact fun n h => Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr ((hd n h).1.trans (by omega)), (hd n h).2.1⟩
          · intro n _ _
            unfold W
            exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
    have small : (D.card : ℝ) ≤ N * e := by
      apply le_of_mul_le_mul_right _ he
      rw [mul_assoc, ← sq]
      exact cost.trans (mul_le_mul_of_nonneg_left
        ((inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < m)).mpr (by rwa [mul_comm])) hNr.le)
    have card : (C (c-e)).card ≤ T.card + D.card := by
      unfold D
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := C (c-e)) (s₂ := T))
      have := Finset.card_sdiff_add_card_inter (C (c-e)) T
      omega
    change ((C (c-e)).card : ℝ) / N ≤ (T.card : ℝ) / N + e
    rw [div_le_iff₀ hNr, add_mul, div_mul_cancel₀ _ hNr.ne']
    have h : ((C (c-e)).card : ℝ) ≤ T.card + (D.card : ℝ) := by exact_mod_cast card
    linarith
  · have sub : T ⊆ insert 0 (C c) := by
      intro n h
      by_cases hn : n = 0
      · simp [hn]
      exact Finset.mem_insert_of_mem ((aux n
        (Finset.mem_range.mp (Finset.mem_filter.mp h).1) hn).1 h)
    change (T.card : ℝ) / N ≤ ((C c).card : ℝ) / N + 1 / N
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hNr.le
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_insert_le ..)

end PhiTruncation

open PhiTruncation

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R1_H1_R1_H1_R1.H1 := by
  intro f hf m e he hm c hc
  let Q := m.factorial
  have hQ : 0 < Q := Nat.factorial_pos m
  let r := ((B Q c Q).card : ℝ) / Q
  change f (c-e) - e ≤ r ∧ r ≤ f c
  have seq : Tendsto (fun k : ℕ => k * Q) atTop atTop := by
    refine tendsto_atTop_mono' _ (.of_forall fun k => ?_) tendsto_id
    exact Nat.le_mul_of_pos_right k hQ
  have ev : ∀ᶠ k : ℕ in atTop,
      (A (c-e)).partialDensity univ (k*Q) ≤ r + e ∧
      r ≤ (A c).partialDensity univ (k*Q) + 1 / (k*Q : ℕ) := by
    filter_upwards [seq.eventually (eventually_ge_atTop m), eventually_gt_atTop 0] with k hk hk0
    have eq : ((B Q c (k*Q)).card : ℝ) / (k*Q : ℕ) = r := by
      rw [periodic_count, Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]
    rw [← eq]
    exact bounds m _ e c he hm hk
  have lo : (A (c-e)).HasDensity (f (c-e)) := hf _ ⟨sub_nonneg.mpr hc.1,
    (sub_le_self _ he.le).trans hc.2⟩
  have hi : (A c).HasDensity (f c) := hf _ ⟨he.le.trans hc.1,hc.2⟩
  unfold Set.HasDensity at lo hi
  constructor
  · exact sub_le_iff_le_add.mpr (le_of_tendsto (lo.comp seq) (ev.mono fun _ h => h.1))
  · have lim := (hi.comp seq).add ((tendsto_const_div_atTop_nhds_zero_nat 1).comp seq)
    rw [add_zero] at lim
    exact ge_of_tendsto lim (ev.mono fun _ h => h.2)
