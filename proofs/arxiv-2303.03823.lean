import OMAStatements.S_arxiv_2303_03823

open OMA.S_arxiv_2303_03823 Finset PowerSeries

namespace OMA.P_arxiv_2303_03823

variable {R : Type} [CommRing R] {r b : ℕ}

theorem exterior_duality (u : Fin r → Rˣ) (j : ℕ) (hj : j ≤ r) :
    ((detRoots u)⁻¹ : Rˣ) * (wedgePower u j : R) =
      wedgePower (fun i => (u i)⁻¹) (r - j) := by
  rw [wedgePower, wedgePower, mul_sum]
  refine Finset.sum_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_
    (fun s _ => compl_compl s) (fun s _ => compl_compl s) ?_
  · intro s hs
    simp [(mem_powersetCard.mp hs).2, Finset.card_compl]
  · intro s hs
    simp [(mem_powersetCard.mp hs).2, Finset.card_compl, Nat.sub_sub_self hj]
  · intro s _
    simp only [← Units.coe_prod, prod_inv_distrib, ← Units.val_mul, detRoots]
    rw [← Finset.prod_mul_prod_compl s u, mul_inv_rev]
    congr 1
    group

theorem approximation (u : Fin r → Rˣ) : zhaoApproximationTerm u = koszulClass u := by
  rw [zhaoApproximationTerm, mul_sum, koszulClass]
  conv_rhs => rw [← Finset.sum_range_reflect _ (r + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ r := by simpa using hj
  rw [show r + 1 - 1 - j = r - j by omega]
  rw [mul_left_comm, exterior_duality u j hj']

theorem koszul_product (u : Fin r → Rˣ) :
    koszulClass u = ∏ i, (1 - (((u i)⁻¹ : Rˣ) : R)) := by
  simp only [sub_eq_add_neg]
  rw [Finset.prod_one_add, Finset.sum_powerset, koszulClass]
  simp only [card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  rw [wedgePower, mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← (mem_powersetCard.mp hs).2, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp

theorem wedge_coeff (q : Fin r → Rˣ) (j : ℕ) :
    derivedWedgePower q Fin.elim0 j = wedgePower q j := by
  rw [derivedWedgePower, lambdaSeries, Fin.prod_univ_zero, mul_one, Finset.prod_one_add]
  rw [map_sum, wedgePower, powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, coeff_C_mul, coeff_X_pow]
  by_cases h : s.card = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem geometric_cancel (x : R) :
    (1 + C x * X) * PowerSeries.mk (fun m => (-x) ^ m) = 1 := by
  ext n
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_mk]
  cases n with
  | zero => simp [coeff_zero_X_mul, coeff_one]
  | succ n => simp [pow_succ']

theorem series_cancel (q : Fin r → Rˣ) (v : Fin b → Rˣ) :
    lambdaSeries (Fin.append q v) v = lambdaSeries q Fin.elim0 := by
  simp only [lambdaSeries, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Fin.prod_univ_zero, mul_one]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp [geometric_cancel]

theorem signed_sum {A : Type} [AddCommGroup A] (k : ℤ) (hk : 0 ≤ k) (w : ℕ → A) :
    -(∑ l ∈ Icc (-k) 0, zhaoSign (l - 1) • w (l + k).toNat) =
      ∑ j ∈ range (k.toNat + 1), ((-1 : ℤ) ^ (k.toNat - j)) • w j := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun l _ => (l + k).toNat) (fun j _ => (j : ℤ) - k)
    ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Icc, mem_range]; omega
  · simp only [mem_Icc, mem_range]; omega
  · simp only [mem_Icc]; omega
  · intro j _
    simp
  · intro l hl
    have hl' := mem_Icc.mp hl
    have hh : ¬ Even (l - 1) ↔ Even (k.toNat - (l + k).toNat) := by
      rw [Int.even_iff, Nat.even_iff]
      omega
    rw [← neg_zsmul, neg_one_pow_eq_ite]
    by_cases h : Even (l - 1)
    · simp [zhaoSign, h, mt hh.mpr (not_not_intro h)]
    · simp [zhaoSign, h, hh.mp h]

theorem push_succ {n : ℕ} {G : Fin (n + 1) → Type} [∀ i, AddCommGroup (G i)]
    (pr : ∀ i : Fin n, G i.succ →+ G i.castSucc) (i : Fin n) (x : G i.succ) :
    chainPushforward pr i.succ x = chainPushforward pr i.castSucc (pr i x) := by
  rcases i with ⟨i, hi⟩
  simp [chainPushforward, chainPushforwardAux, Fin.succ, Fin.castSucc]

theorem telescope {A : Type} [AddCommGroup A] {n : ℕ} (f : Fin (n + 1) → A) :
    (∑ i : Fin n, (f i.castSucc - f i.succ)) = f 0 - f (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  calc
    _ = ((∑ i : Fin n, f i.castSucc) + f (Fin.last n)) -
        (f 0 + ∑ i : Fin n, f i.succ) + (f 0 - f (Fin.last n)) := by abel
    _ = _ := by rw [← Fin.sum_univ_castSucc, ← Fin.sum_univ_succ f, sub_self, zero_add]

end OMA.P_arxiv_2303_03823

open OMA.P_arxiv_2303_03823

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_03823.main := by
  refine ⟨fun R _ r u => ⟨exterior_duality u, approximation u, koszul_product u⟩, ?_, ?_⟩
  · intro R _ r b q v
    have hs := series_cancel q v
    have hw (j : ℕ) : derivedWedgePower (Fin.append q v) v j = wedgePower q j := by
      unfold derivedWedgePower
      rw [hs]
      exact wedge_coeff q j
    have hd : derivedDet (Fin.append q v) v = detRoots q := by
      simp [derivedDet, detRoots, Fin.prod_univ_add, mul_assoc]
    refine ⟨wedge_coeff q, hs, ?_, hd, ?_⟩
    · intro j hj
      rw [hw, wedgePower, powersetCard_eq_empty.mpr (by simpa), sum_empty]
    · simpa [zhaoComplexTerm, hd, hw, zhaoApproximationTerm] using
        (approximation q).trans (koszul_product q)
  · intro n vdim G _ H _ pr p vir dimZ rk wedgeTerm hz hr hn hp S
    constructor
    · intro i hi
      have hi' : 0 ≤ rk i := (mem_filter.mp hi).2
      have := hr i
      omega
    · let f (i : Fin (n + 1)) : G 0 := chainPushforward pr i (vir i)
      have h0 : f 0 = vir 0 := rfl
      have hlast : f (Fin.last n) = 0 := by simp [f, hz]
      rw [← h0, ← sub_zero (f 0), ← hlast, ← telescope f]
      rw [show S = univ.filter (fun i => 0 ≤ rk i) by rfl, sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [f, push_succ, ← map_sub]
      by_cases hi : 0 ≤ rk i
      · rw [if_pos hi, hp i hi, sub_add_eq_sub_sub, sub_self, zero_sub, ← map_neg,
          signed_sum _ hi]
      · rw [if_neg hi, hn i (lt_of_not_ge hi), sub_self, map_zero]
