import OMAStatements.S_mo_131227

open Matrix

namespace W131227

/-- A positive semidefinite rational form whose only integral zero is 0 has finite integral sublevel sets. -/
lemma finite_sublevel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) (hS : S.IsSymm)
    (hpos : ∀ x : Fin n → ℚ, 0 ≤ x ⬝ᵥ S *ᵥ x)
    (hdef : ∀ x : Fin n → ℤ, (fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ (fun i => (x i : ℚ)) = 0 → x = 0)
    (c : ℚ) : {x : Fin n → ℤ | (fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ (fun i => (x i : ℚ)) ≤ c}.Finite := by
  have hsym : ∀ x y : Fin n → ℚ, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq, dotProduct_comm]
  have CS : ∀ x y : Fin n → ℚ, (x ⬝ᵥ S *ᵥ y) ^ 2 ≤ (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S *ᵥ y) := by
    intro x y
    have hq : ∀ t : ℚ, 0 ≤ (y ⬝ᵥ S *ᵥ y) * (t * t) + (2 * (x ⬝ᵥ S *ᵥ y)) * t + x ⬝ᵥ S *ᵥ x := by
      intro t
      have := hpos (x + t • y)
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at this
      rw [hsym y x] at this
      linear_combination this
    have := discrim_le_zero hq
    rw [discrim] at this
    nlinarith
  have hdet : S.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hSv⟩ := exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨⟨d, hd⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
    have hd0 : (d : ℚ) ≠ 0 := by
      exact_mod_cast nonZeroDivisors.ne_zero hd
    have : ∀ i, ∃ z : ℤ, (z : ℚ) = d * v i := by
      intro i
      obtain ⟨z, hz⟩ := hb i
      exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
    choose w hw using this
    have hwv : (fun i => (w i : ℚ)) = (d : ℚ) • v := funext fun i => by simp [hw]
    have hw0 : w = 0 := hdef w (by rw [hwv, mulVec_smul, hSv]; simp)
    apply hv
    funext i
    have := hw i
    rw [hw0] at this
    simpa [hd0] using this.symm
  have hbound : ∀ i, ∃ K : ℚ, ∀ x : Fin n → ℚ, x ⬝ᵥ S *ᵥ x ≤ c → (x i) ^ 2 ≤ K := by
    intro i
    set w : Fin n → ℚ := S⁻¹ *ᵥ Pi.single i 1 with hw
    have hSw : S *ᵥ w = Pi.single i 1 := by
      rw [hw, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
    refine ⟨c * (w ⬝ᵥ S *ᵥ w), fun x hx => ?_⟩
    have h1 := CS x w
    rw [hSw, dotProduct_single, mul_one] at h1
    rw [hSw]
    have h2 : 0 ≤ w ⬝ᵥ Pi.single i 1 := by rw [← hSw]; exact hpos w
    rw [hSw] at *
    exact h1.trans (mul_le_mul_of_nonneg_right hx h2)
  choose K hK using hbound
  have : ∀ i, ∃ N : ℤ, ∀ z : ℤ, (z : ℚ) ^ 2 ≤ K i → z ∈ Set.Icc (-N) N := by
    intro i
    refine ⟨⌈K i⌉, fun z hz => ?_⟩
    have h1 : z ^ 2 ≤ ⌈K i⌉ := by
      have : (z : ℚ) ^ 2 ≤ (⌈K i⌉ : ℚ) := hz.trans (Int.le_ceil _)
      exact_mod_cast this
    have h2 : |z| ≤ z ^ 2 := by
      rw [← Int.natCast_natAbs]; exact Int.natAbs_le_self_sq z
    exact abs_le.1 (h2.trans h1)
  choose N hN using this
  refine Set.Finite.subset (Set.Finite.pi fun i => Set.finite_Icc (-(N i)) (N i)) fun x hx i _ => ?_
  exact hN i _ (hK i _ hx)

lemma iso_finite (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (h : Fin n → ℤ) (hB : B.IsSymm)
    (hh : 0 < h ⬝ᵥ B *ᵥ h)
    (hneg : ∀ x : Fin n → ℤ, x ⬝ᵥ B *ᵥ h = 0 → x ≠ 0 → x ⬝ᵥ B *ᵥ x < 0) :
    {M : Matrix (Fin n) (Fin n) ℤ | Mᵀ * B * M = B ∧ M *ᵥ h = h}.Finite := by
  have hsym : ∀ x y : Fin n → ℤ, x ⬝ᵥ B *ᵥ y = y ⬝ᵥ B *ᵥ x := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]
  set q : ℤ := h ⬝ᵥ B *ᵥ h with hq
  let Q : (Fin n → ℤ) → ℤ := fun x => 2 * (x ⬝ᵥ B *ᵥ h) ^ 2 - q * (x ⬝ᵥ B *ᵥ x)
  have hodge : ∀ x : Fin n → ℤ, q * (x ⬝ᵥ B *ᵥ x) ≤ (x ⬝ᵥ B *ᵥ h) ^ 2 := by
    intro x
    set p : ℤ := x ⬝ᵥ B *ᵥ h with hp
    set y : Fin n → ℤ := q • x - p • h with hy
    have hperp : y ⬝ᵥ B *ᵥ h = 0 := by
      rw [hy, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← hp, ← hq, smul_eq_mul, smul_eq_mul]
      ring
    have hyy : y ⬝ᵥ B *ᵥ y = q * (q * (x ⬝ᵥ B *ᵥ x) - p ^ 2) := by
      simp only [hy, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [hsym h x, ← hp, ← hq]
      ring
    have hle : y ⬝ᵥ B *ᵥ y ≤ 0 := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (hneg y hperp h0).le
    rw [hyy] at hle
    nlinarith
  have hQdef : ∀ x, Q x ≤ 0 → x = 0 := by
    intro x hx
    have h1 := hodge x
    have h2 : (x ⬝ᵥ B *ᵥ h) ^ 2 = 0 := by
      have := sq_nonneg (x ⬝ᵥ B *ᵥ h)
      simp only [Q] at hx
      omega
    have h3 : x ⬝ᵥ B *ᵥ h = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
    by_contra h0
    have h4 := hneg x h3 h0
    simp only [Q, h3] at hx
    nlinarith
  have hQ0 : ∀ x, 0 ≤ Q x := by
    intro x
    have h1 := hodge x
    have := sq_nonneg (x ⬝ᵥ B *ᵥ h)
    simp only [Q]; omega
  let v : Fin n → ℤ := B *ᵥ h
  let Sz : Matrix (Fin n) (Fin n) ℤ := 2 • vecMulVec v v - q • B
  have hSz : ∀ x, x ⬝ᵥ Sz *ᵥ x = Q x := by
    intro x
    simp only [Sz, Q, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, v, op_smul_eq_smul]
    rw [dotProduct_comm (B *ᵥ h) x]
    ring
  let S : Matrix (Fin n) (Fin n) ℚ := Sz.map (Int.castRingHom ℚ)
  have hcast : ∀ x : Fin n → ℤ, (fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ (fun i => (x i : ℚ)) = (Q x : ℚ) := by
    intro x
    have e1 : (fun i => (x i : ℚ)) = (Int.castRingHom ℚ) ∘ x := rfl
    have e2 : S *ᵥ ((Int.castRingHom ℚ) ∘ x) = (Int.castRingHom ℚ) ∘ (Sz *ᵥ x) := by
      funext i; exact ((Int.castRingHom ℚ).map_mulVec Sz x i).symm
    rw [e1, e2, ← (Int.castRingHom ℚ).map_dotProduct, hSz]; rfl
  have hSs : S.IsSymm := by
    refine IsSymm.map ?_ _
    refine IsSymm.sub (IsSymm.smul ?_ _) (hB.smul _)
    exact transpose_vecMulVec v v
  have hpos : ∀ x : Fin n → ℚ, 0 ≤ x ⬝ᵥ S *ᵥ x := by
    intro x
    obtain ⟨⟨d, hd⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
    have hd0 : (d : ℚ) ≠ 0 := by
      exact_mod_cast nonZeroDivisors.ne_zero hd
    have : ∀ i, ∃ z : ℤ, (z : ℚ) = d * x i := by
      intro i
      obtain ⟨z, hz⟩ := hb i
      exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
    choose w hw using this
    have hwv : (fun i => (w i : ℚ)) = (d : ℚ) • x := funext fun i => by simp [hw]
    have h1 := hcast w
    rw [hwv, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h1
    have h2 : (0 : ℚ) ≤ (Q w : ℚ) := by exact_mod_cast hQ0 w
    rw [← h1] at h2
    exact nonneg_of_mul_nonneg_right h2 (mul_self_pos.2 hd0)
  have hfin : ∀ c : ℤ, {x : Fin n → ℤ | Q x ≤ c}.Finite := by
    intro c
    refine (finite_sublevel S hSs hpos (fun x hx => ?_) c).subset fun x hx => ?_
    · rw [hcast] at hx
      exact hQdef x (by exact_mod_cast hx.le)
    · simp only [Set.mem_setOf_eq, hcast]; exact_mod_cast hx
  have hcol : ∀ j : Fin n, {x : Fin n → ℤ | Q x ≤ Q (Pi.single j 1)}.Finite := fun j => hfin _
  have hT : Set.Finite {M : Matrix (Fin n) (Fin n) ℤ | ∀ j, Mᵀ j ∈ {x : Fin n → ℤ | Q x ≤ Q (Pi.single j 1)}} := by
    have := Set.Finite.pi hcol
    refine (this.preimage (f := fun M : Matrix (Fin n) (Fin n) ℤ => fun j => Mᵀ j) ?_).subset
      fun M hM j _ => hM j
    intro M _ M' _ hMM
    exact transpose_injective hMM
  refine hT.subset fun M hM j => ?_
  obtain ⟨h1, h2⟩ := hM
  have hiso : ∀ x y : Fin n → ℤ, (M *ᵥ x) ⬝ᵥ B *ᵥ (M *ᵥ y) = x ⬝ᵥ B *ᵥ y := by
    intro x y
    conv_rhs => rw [← h1]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have hQM : ∀ x, Q (M *ᵥ x) = Q x := by
    intro x
    have e := hiso x h
    rw [h2] at e
    simp only [Q]
    rw [e, hiso]
  have : Mᵀ j = M *ᵥ Pi.single j 1 := by
    rw [mulVec_single_one]; rfl
  show Q (Mᵀ j) ≤ Q (Pi.single j 1)
  rw [this, hQM]

lemma cyclic_part (G : Type) [Group G] [Finite G] (ρ : G →* Matrix (Fin 22) (Fin 22) ℤ) (χ : G →* ℂˣ)
    (hχ : ∀ g, (((ρ g).charpoly).map (Int.castRingHom ℂ)).IsRoot (χ g : ℂ)) :
    χ.ker.Normal ∧ IsCyclic (G ⧸ χ.ker) ∧ Nat.totient (Nat.card (G ⧸ χ.ker)) ≤ 22 := by
  have e := QuotientGroup.quotientKerEquivRange χ
  haveI : Finite χ.range := Finite.of_equiv _ e.toEquiv
  haveI : IsCyclic χ.range := inferInstance
  refine ⟨inferInstance, isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
  rw [Nat.card_congr e.toEquiv]
  obtain ⟨⟨z, g, hg⟩, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := χ.range)
  rw [← hz, ← Subgroup.orderOf_coe]
  show Nat.totient (orderOf z) ≤ 22
  have hz0 : 0 < orderOf z := by
    have : IsOfFinOrder g := isOfFinOrder_of_finite g
    rw [← hg]; exact (χ.isOfFinOrder this).orderOf_pos
  set m := orderOf z with hm
  have hprim : IsPrimitiveRoot (z : ℂ) m := by
    rw [hm, ← orderOf_units]; exact IsPrimitiveRoot.orderOf _
  set p : Polynomial ℚ := ((ρ g).charpoly).map (Int.castRingHom ℚ) with hp
  have haev : Polynomial.aeval (z : ℂ) p = 0 := by
    have h := hχ g
    rw [hg] at h
    rw [hp, Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rw [this, ← Polynomial.eval_map]
    exact h
  have hdvd : Polynomial.cyclotomic m ℚ ∣ p := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hz0]
    exact minpoly.dvd ℚ _ haev
  have hp0 : p ≠ 0 := ((Matrix.charpoly_monic _).map _).ne_zero
  have := Polynomial.natDegree_le_of_dvd hdvd hp0
  rwa [Polynomial.natDegree_cyclotomic, hp, (Matrix.charpoly_monic _).natDegree_map,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this

end W131227

theorem OMA.solution : type_of% @OMA.S_mo_131227.main := by
  refine ⟨?_, W131227.iso_finite, W131227.cyclic_part⟩
  intro N _ G _ _ _ A hadd hinv hA
  obtain ⟨a, ha⟩ := hA
  haveI := Fintype.ofFinite G
  have hsum : ∀ s : Finset G, s.Nonempty → ∑ g ∈ s, g • a ∈ A := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton g => simpa using hinv g a ha
    | cons g s hg _ ih =>
      rw [Finset.sum_cons]
      exact hadd _ (hinv g a ha) _ ih
  refine ⟨∑ g : G, g • a, hsum _ Finset.univ_nonempty, fun g => ?_⟩
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => (mul_smul g x a).symm
