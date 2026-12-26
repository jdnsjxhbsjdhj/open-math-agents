import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R1

/-!
Each position m in (n/3,n] pays against the largest multiple of m up to n.
Thus b in (n/3,n/2] and 2b each contribute 1/(2b) to the same slot.
This covers b in full if selected, and also records the full cost of losing
that choice when a smaller divisor occupies 2b. Distinct selected divisors
cannot occupy the same slot.
-/

/-- Two ordinary harmonic interval sums, independent of the packing. -/
def H1 : Prop :=
  let band (n : ℕ) : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun m => n < 3 * m)
  let slot (n m : ℕ) : ℕ := if n < 2 * m then m else 2 * m
  let weight (n m : ℕ) : ℝ := 1 / (slot n m : ℝ)
  let budget : ℝ :=
    Real.log 2 + Real.log (3 / 2) / 2
  Filter.Tendsto (fun n => ∑ m ∈ band n, weight n m) Filter.atTop (nhds budget)

/-- Pack only divisors in (√n,n/3] with a positive deficit.
The available budget is approximately 0.104 of the original unit. -/
def H2 : Prop :=
  let band (n : ℕ) : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun m => n < 3 * m)
  let slot (n m : ℕ) : ℕ := if n < 2 * m then m else 2 * m
  let weight (n m : ℕ) : ℝ := 1 / (slot n m : ℝ)
  let multiples (n a : ℕ) : Finset ℕ :=
    (band n).filter (fun m => a ∣ slot n m)
  let credit (n a : ℕ) : ℝ :=
    ∑ m ∈ multiples n a, weight n m
  let budget : ℝ :=
    Real.log 2 + Real.log (3 / 2) / 2
  ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (B : Finset ℕ), Erdos542.IsLcmFree n B →
      (∀ a ∈ B, n < a * a ∧ 3 * a ≤ n ∧ credit n a < 1 / (a : ℝ)) →
      ∑ a ∈ B, (1 / (a : ℝ) - credit n a) ≤ 1 - budget + e n

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1.H3 := by
  let band (n : ℕ) : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun m => n < 3 * m)
  let slot (n m : ℕ) : ℕ := if n < 2 * m then m else 2 * m
  let weight (n m : ℕ) : ℝ := 1 / (slot n m : ℝ)
  let multiples (n a : ℕ) : Finset ℕ :=
    (band n).filter (fun m => a ∣ slot n m)
  let credit (n a : ℕ) : ℝ :=
    ∑ m ∈ multiples n a, weight n m
  let budget : ℝ :=
    Real.log 2 + Real.log (3 / 2) / 2

  have weight_nonneg (n m : ℕ) : 0 ≤ weight n m := by
    dsimp only [weight]
    positivity

  have covered (n a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) (h : n < 3 * a) :
      1 / (a : ℝ) ≤ credit n a := by
    have ar : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have pay (S : Finset ℕ) (hs : S ⊆ multiples n a) :
        ∑ m ∈ S, weight n m ≤ credit n a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => weight_nonneg n m)
    by_cases u : n < 2 * a
    · have h1 : a ∈ multiples n a := by simp [multiples, band, ha, han, h, slot, u]
      apply le_trans _ (pay {a} (by simp [h1]))
      simp [weight, slot, u]
    have v : n < 2 * (2 * a) := by omega
    have h1 : a ∈ multiples n a := by
      simp [multiples, band, ha, han, h, slot, u]
    have h2 : 2 * a ∈ multiples n a := by
      simp [multiples, band, slot, v, show 1 ≤ 2*a by omega,
        show 2*a ≤ n by omega, show n < 3*(2*a) by omega]
    apply le_trans _ (pay {a, 2*a} (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩))
    simp only [Finset.sum_insert (show a ∉ ({2*a} : Finset ℕ) by simp; omega), Finset.sum_singleton]
    simp only [weight, slot, if_neg u, if_pos v, Nat.cast_mul, Nat.cast_ofNat]
    field_simp <;> linarith

  have packed (n : ℕ) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A) :
      ∑ a ∈ A, credit n a ≤ ∑ m ∈ band n, weight n m := by
    have hd : (A : Set ℕ).PairwiseDisjoint (multiples n) := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro m hm hm'
      obtain ⟨hmB, ham⟩ := Finset.mem_filter.mp hm
      have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hmB).1
      have hslot : 1 ≤ slot n m ∧ slot n m ≤ n := by
        dsimp only [slot]
        split <;> omega
      have hl := Nat.le_of_dvd hslot.1 (Nat.lcm_dvd ham (Finset.mem_filter.mp hm').2)
      exact (hA.2 ha hb hab).not_ge (hl.trans hslot.2)
    dsimp only [credit]
    rw [← Finset.sum_biUnion hd]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun m _ _ => weight_nonneg n m)
    intro m hm
    obtain ⟨a, _, ham⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_filter.mp ham).1

  intro hlim hdef
  change Filter.Tendsto (fun n => ∑ m ∈ band n, weight n m) Filter.atTop (nhds budget) at hlim
  obtain ⟨e, he, hb⟩ := hdef
  refine ⟨fun n => (∑ m ∈ band n, weight n m) - budget + e n, ?_, ?_⟩
  · simpa using (hlim.sub (tendsto_const_nhds (x := budget))).add he
  intro n A hA hs
  let B := A.filter (fun a => credit n a < 1 / (a : ℝ))
  have sub : B ⊆ A := Finset.filter_subset _ _
  have free : Erdos542.IsLcmFree n B :=
    ⟨sub.trans hA.1, hA.2.mono (Finset.coe_subset.mpr sub)⟩
  have bound := hb n B free (by
    intro a ha
    obtain ⟨haA, lt⟩ := Finset.mem_filter.mp ha
    have hi := Finset.mem_Icc.mp (hA.1 haA)
    exact ⟨hs a haA, le_of_not_gt (fun h => lt.not_ge (covered n a hi.1 hi.2 h)), lt⟩)
  change ∑ a ∈ B, (1 / (a : ℝ) - credit n a) ≤ 1 - budget + e n at bound
  have diff : ∑ a ∈ A, (1 / (a : ℝ) - credit n a) ≤
      ∑ a ∈ B, (1 / (a : ℝ) - credit n a) := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun a => credit n a < 1 / (a : ℝ))
      (fun a => 1 / (a : ℝ) - credit n a)]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun a ha =>
      sub_nonpos.mpr (le_of_not_gt (Finset.mem_filter.mp ha).2))
  rw [Finset.sum_sub_distrib] at diff
  linarith only [diff, bound, packed n A hA]

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R1
