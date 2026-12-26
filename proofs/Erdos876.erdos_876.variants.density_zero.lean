import FormalConjectures.ErdosProblems.«876»

/-! A disjoint-translate packing proof of zero density. -/
-- Original proof: @marcusbuffett. Earlier shortening: @mnewlin.

open Finset Erdos876 Filter

theorem OMA.solution : type_of% @Erdos876.erdos_876.variants.density_zero := by
  classical
  intro A ha hs
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  obtain ⟨F, hF, rfl⟩ := ha.exists_subset_card_eq k
  let S := ∑ a ∈ F, a
  have hS {a} (h : a ∈ F) : a ≤ S := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h
  refine ⟨S + #F * (S + 1) + 1, fun n hn => ?_⟩
  let T := (Ico (S + 1) n).filter (· ∈ A)
  have hT {z} (hz : z ∈ T) : S < z ∧ z < n ∧ z ∈ A := by simpa [T, and_assoc] using hz
  let f (p : ℕ × ℕ) := (∑ a ∈ F.filter (· < p.1), a) + p.2
  have hcoll {i j x y : ℕ} (hi : i ∈ F) (hij : i < j) (hx : x ∈ A) (hy : y ∈ T)
      (he : f (i, x) = f (j, y)) : False := by
    let D := F.filter (· < j) \ F.filter (· < i)
    have hsum : (∑ a ∈ D, a) + ∑ a ∈ F.filter (· < i), a = ∑ a ∈ F.filter (· < j), a :=
      sum_sdiff (monotone_filter_right _ fun a _ h => h.trans hij)
    have hle : i ≤ ∑ a ∈ D, a :=
      single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (by simp [D, hi, hij])
    have := (hs i (hF hi)).1
    have hD : D ⊆ F := sdiff_subset.trans (filter_subset _ _)
    have hlt : ∀ a ∈ F, a < y := fun a ha => (hS ha).trans_lt (hT hy).1
    have hny : y ∉ D := fun hm => (hlt y (hD hm)).false
    dsimp [f] at he
    have hyx : y < x := by omega
    refine (hs x hx).2 ⟨insert y D, fun a ha => ?_, by rw [sum_insert hny]; omega⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨(hT hy).2.2, hyx⟩
    · exact ⟨hF (hD ha), (hlt a (hD ha)).trans hyx⟩
  have hinj : Set.InjOn f ↑(F ×ˢ T) := by
    rintro ⟨i, x⟩ hix ⟨j, y⟩ hjy he
    simp only [coe_product, Set.mem_prod, mem_coe] at hix hjy
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hcoll hix.1 h (hT hix.2).2.2 hjy.2 he).elim
    · simp_all [f]
    · exact (hcoll hjy.1 h (hT hjy.2).2.2 hix.2 he.symm).elim
  have hpack : #F * #T ≤ n + S := by
    rw [← card_product, ← card_image_of_injOn hinj, ← card_range (n + S)]
    refine card_le_card (image_subset_iff.2 fun p hp => mem_range.2 ?_)
    have := (hT (mem_product.mp hp).2).2.1
    have : ∑ a ∈ F.filter (· < p.1), a ≤ S := sum_le_sum_of_subset (filter_subset _ _)
    dsimp [f]; omega
  have hcard : (A ∩ Set.Iio n).ncard ≤ #T + (S + 1) := by
    have h : A ∩ Set.Iio n ⊆ ↑(T ∪ range (S + 1)) := fun a ⟨_, h⟩ => by
      simp_all [T]; omega
    grw [Set.ncard_le_ncard h, Set.ncard_coe_finset, card_union_le, card_range]
  have hle : (#F : ℝ) * (A ∩ Set.Iio n).ncard ≤ 2 * n := by
    exact_mod_cast (show #F * (A ∩ Set.Iio n).ncard ≤ 2 * n by nlinarith)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg #F)
  nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hk) hpos]
