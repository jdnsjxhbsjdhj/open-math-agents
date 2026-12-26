import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of `KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H3.R1.H1`

We prove all three base-stage invariants of the generic diagonal `(m + 2)`-form
`a₀ = ⟨X_0, ..., X_{m+1}⟩` over `K₀ = FractionRing (MvPolynomial (Fin (m + 2)) ℚ)` for every
`r ≥ 3` and odd `m` with `2 ^ r < m + 2 < 2 ^ (r + 1)`:
1. Anisotropy of `a₀` over `K₀`.
2. `NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares K₀ a₀))`.
3. Non-similarity of `a₀` to any subform of an `(r + 1)`-fold Pfister form over `K₀`.

Architecture:
- Embed `K₀` into the Hahn series field `H n := HahnSeries (Lex (Fin n → ℤ)) (AlgebraicClosure ℚ)`
  by sending `X_i ↦ single (e_i) 1`. Every nonzero element of `H n` with even valuation is a square
  via `AlgebraicClosure.isAlgClosed` and `HahnSeries.Binomial`.
- Distinct mod-2 valuations yield no-cancellation, proving anisotropy of `a₀` over `H n` and `K₀`.
- Polarizing a putative Pfister subform embedding `T` over `K₀` base-changes `T` to `H n`; the
  mod-2 valuations of `u_0, ..., u_r` are either `ZMod 2`-independent (forcing `m + 1 ≤ r + 1`,
  impossible since `2 ^ r < m + 2` and `r ≥ 3`) or dependent (giving a `2 ^ r`-dimensional totally
  isotropic subspace meeting the `(m + 2)`-dimensional anisotropic image of `T_H` nontrivially).
- Define the explicit `2 ^ n`-dimensional twisted Clifford algebra `TwistedCl n` over `K₀`, prove it
  has no zero divisors via the doubled valuation `2 • ord(x s) + 1_s`, lift `CliffordAlgebra` onto
  `TwistedCl n`, show surjectivity and `finrank ≤ 2 ^ n` via sorted-list spanning, and conclude
  injectivity and `NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares K₀ a₀))`.
-/

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1_H1

open scoped BigOperators

/- ### Section 1: Ambient Hahn Series Field and Square Roots of Units -/

private abbrev Γ (n : ℕ) := Lex (Fin n → ℤ)
private abbrev k := AlgebraicClosure ℚ
private abbrev H (n : ℕ) := HahnSeries (Γ n) k

private def basisVec (n : ℕ) (i : Fin n) : Γ n := toLex (Pi.single i (1 : ℤ))

private noncomputable def genT (n : ℕ) (i : Fin n) : H n :=
  HahnSeries.single (basisVec n i) (1 : k)

private lemma genT_ne_zero (n : ℕ) (i : Fin n) : genT n i ≠ 0 := by
  simp [genT]

private lemma order_genT (n : ℕ) (i : Fin n) : (genT n i).order = basisVec n i := by
  simp [genT, HahnSeries.order_single]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma hahn_pow_one (n : ℕ) (x : HahnSeries.orderTopSubOnePos (Γ n) k) :
    x ^ (1 : k) = x := by
  apply SetLike.coe_eq_coe.mp
  apply Units.val_inj.mp
  change (HahnSeries.SummableFamily.binomialFamily (x.1 : H n) (1 : k)).hsum = (x.1 : H n)
  ext g
  rw [HahnSeries.SummableFamily.coeff_hsum]
  have hsupp : ∀ d : ℕ, d ≠ 0 → d ≠ 1 →
      ((HahnSeries.SummableFamily.binomialFamily (x.1 : H n) (1 : k) d).coeff g) = 0 := by
    intro d hd0 hd1
    rw [HahnSeries.SummableFamily.binomialFamily_apply x.2]
    have hch : Ring.choose (1 : k) d = 0 := by
      have h1 : (1 : k) = ((1 : ℕ) : k) := by simp
      rw [h1, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : 1 < d), Nat.cast_zero]
    simp [hch]
  rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1} : Finset ℕ))]
  · simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    rw [HahnSeries.SummableFamily.binomialFamily_apply x.2,
      HahnSeries.SummableFamily.binomialFamily_apply x.2]
    simp
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hd (hsupp d hnot.1 hnot.2)

private lemma exists_sqrt_of_order_zero {n : ℕ} {x : H n} (hx : x ≠ 0) (hord : x.order = 0) :
    ∃ y : H n, y ^ 2 = x := by
  have hlc : x.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hx
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq x.leadingCoeff (by norm_num : 0 < 2)
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hd; exact hlc hd.symm
  have hC_ne : (HahnSeries.C (d⁻¹ ^ 2) : H n) ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : H n => z.coeff 0) h
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0
    exact pow_ne_zero 2 (inv_ne_zero hd0) h0
  let u : H n := HahnSeries.C (d⁻¹ ^ 2) * x
  have hu_ne : u ≠ 0 := mul_ne_zero hC_ne hx
  have hu_ord : u.order = 0 := by
    rw [HahnSeries.order_mul hC_ne hx, HahnSeries.order_C, hord, add_zero]
  have hu_lc : u.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hu_ord]
    have hcoeff : u.coeff 0 = (d⁻¹ ^ 2) * x.coeff 0 := by
      simp only [u, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    rw [hcoeff, ← hord, ← HahnSeries.leadingCoeff_eq, ← hd]
    field_simp [hd0]
  have hu_pos : (0 : WithTop (Γ n)) < (u - 1).orderTop := by
    rw [HahnSeries.orderTop_self_sub_one_pos_iff]
    refine ⟨?_, hu_lc⟩
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne, hu_ord]
    rfl
  let uPos : HahnSeries.orderTopSubOnePos (Γ n) k := HahnSeries.toOrderTopSubOnePos hu_pos
  let rPos : HahnSeries.orderTopSubOnePos (Γ n) k := uPos ^ ((1 : k) / 2)
  have hr_sq : rPos * rPos = uPos := by
    rw [← HahnSeries.pow_add]
    have hhalf : (1 : k) / 2 + (1 : k) / 2 = 1 := by ring
    rw [hhalf, hahn_pow_one]
  have hr_val : ((rPos.1 : H n) ^ 2) = u := by
    have h1 := congrArg (fun z : HahnSeries.orderTopSubOnePos (Γ n) k => (z.1 : H n)) hr_sq
    simpa [sq, uPos] using h1
  refine ⟨HahnSeries.C d * (rPos.1 : H n), ?_⟩
  rw [mul_pow, hr_val]
  have hC : (HahnSeries.C d : H n) ^ 2 * HahnSeries.C (d⁻¹ ^ 2) = 1 := by
    rw [← map_pow, ← map_mul]
    have : d ^ 2 * d⁻¹ ^ 2 = 1 := by field_simp [hd0]
    rw [this, map_one]
  calc (HahnSeries.C d : H n) ^ 2 * u
      = ((HahnSeries.C d : H n) ^ 2 * HahnSeries.C (d⁻¹ ^ 2)) * x := by simp only [u, mul_assoc]
    _ = x := by rw [hC, one_mul]

/- ### Section 2: Valuation, Parity Map, Squares, and No-Cancellation in `H n` -/

private noncomputable def ordH {n : ℕ} (x : H n) : Γ n := x.order

private def par {n : ℕ} (g : Γ n) : Fin n → ZMod 2 := fun i => (ofLex g i : ZMod 2)

private lemma par_zero {n : ℕ} : par (0 : Γ n) = 0 := by
  ext i
  change ((0 : ℤ) : ZMod 2) = 0
  simp

private lemma par_add {n : ℕ} (g₁ g₂ : Γ n) : par (g₁ + g₂) = par g₁ + par g₂ := by
  ext i
  change ((ofLex g₁ i + ofLex g₂ i : ℤ) : ZMod 2) = (ofLex g₁ i : ZMod 2) + (ofLex g₂ i : ZMod 2)
  push_cast
  rfl

private lemma par_neg {n : ℕ} (g : Γ n) : par (-g) = par g := by
  ext i
  simp only [par, ofLex_neg, Pi.neg_apply, Int.cast_neg]
  exact CharTwo.neg_eq _

private lemma par_two_smul {n : ℕ} (g : Γ n) : par (2 • g) = 0 := by
  ext i
  change (((2 : ℤ) * ofLex g i : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma ofLex_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Γ n) :
    ofLex (∑ i ∈ s, f i) = ∑ i ∈ s, ofLex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ofLex (f a) + ofLex (∑ i ∈ s, f i) = ofLex (f a) + ∑ i ∈ s, ofLex (f i)
    rw [ih]

private lemma ordH_one {n : ℕ} : ordH (1 : H n) = 0 := HahnSeries.order_one

private lemma ordH_neg_one {n : ℕ} : ordH (-1 : H n) = 0 := by
  rw [ordH, HahnSeries.order_neg, HahnSeries.order_one]

private lemma ordH_mul {n : ℕ} {x y : H n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordH (x * y) = ordH x + ordH y :=
  HahnSeries.order_mul hx hy

private lemma ordH_inv {n : ℕ} {x : H n} (hx : x ≠ 0) : ordH x⁻¹ = -ordH x := by
  have h1 : ordH (x * x⁻¹) = ordH x + ordH x⁻¹ := ordH_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ordH_one] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

private lemma ordH_div {n : ℕ} {x y : H n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordH (x / y) = ordH x - ordH y := by
  rw [div_eq_mul_inv, ordH_mul hx (inv_ne_zero hy), ordH_inv hy, sub_eq_add_neg]

private lemma ordH_pow {n : ℕ} {x : H n} (hx : x ≠ 0) (d : ℕ) : ordH (x ^ d) = d • ordH x := by
  induction d with
  | zero => rw [pow_zero, ordH_one, zero_nsmul]
  | succ d ih =>
    rw [pow_succ, ordH_mul (pow_ne_zero d hx) hx, ih, succ_nsmul]

private lemma ordH_zpow {n : ℕ} {x : H n} (hx : x ≠ 0) (z : ℤ) : ordH (x ^ z) = z • ordH x := by
  cases z with
  | ofNat d => simpa using ordH_pow hx d
  | negSucc d =>
    rw [zpow_negSucc, ordH_inv (pow_ne_zero _ hx), ordH_pow hx (d + 1)]
    exact (negSucc_zsmul (ordH x) d).symm

private lemma ordH_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → H n)
    (hf : ∀ i ∈ s, f i ≠ 0) : ordH (∏ i ∈ s, f i) = ∑ i ∈ s, ordH (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ordH_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [ordH_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

private lemma par_genT {n : ℕ} (i : Fin n) : par (ordH (genT n i)) = Pi.single i (1 : ZMod 2) := by
  ext j
  rw [ordH, order_genT]
  by_cases hij : j = i
  · subst hij; simp [par, basisVec]
  · simp [par, basisVec, hij]

private lemma par_mul {n : ℕ} {x y : H n} (hx : x ≠ 0) (hy : y ≠ 0) :
    par (ordH (x * y)) = par (ordH x) + par (ordH y) := by
  rw [ordH_mul hx hy, par_add]

private lemma par_sq {n : ℕ} {x : H n} (hx : x ≠ 0) : par (ordH (x ^ 2)) = 0 := by
  rw [ordH_pow hx 2, par_two_smul]

private lemma exists_sq_of_par_zero {n : ℕ} {x : H n} (hx : x ≠ 0) (hpar : par (ordH x) = 0) :
    ∃ y : H n, y ^ 2 = x := by
  let g : Fin n → ℤ := fun i => ofLex (ordH x) i / 2
  have hg2 : ∀ i : Fin n, 2 * g i = ofLex (ordH x) i := by
    intro i
    have h0 : ((ofLex (ordH x) i : ℤ) : ZMod 2) = 0 := congrFun hpar i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact Int.mul_ediv_cancel' h0
  let m : H n := ∏ i : Fin n, (genT n i) ^ (g i)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (genT_ne_zero n i)
  have hm_ord : ordH m = toLex g := by
    rw [ordH_prod Finset.univ _ (fun i _ => zpow_ne_zero _ (genT_ne_zero n i))]
    apply ofLex.injective
    ext j
    rw [ofLex_finset_sum, Finset.sum_apply, ofLex_toLex]
    have hterm : ∀ i : Fin n, ofLex (ordH ((genT n i) ^ (g i))) j = if j = i then g i else 0 := by
      intro i
      rw [ordH_zpow (genT_ne_zero n i), ordH, order_genT]
      change g i * (Pi.single (M := fun _ => ℤ) i (1 : ℤ) j) = if j = i then g i else 0
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp [hterm]
  have hm2_ord : ordH (m ^ 2) = ordH x := by
    rw [ordH_pow hm0 2, hm_ord]
    apply ofLex.injective
    ext i
    change 2 * g i = ofLex (ordH x) i
    exact hg2 i
  let u : H n := x / m ^ 2
  have hu0 : u ≠ 0 := div_ne_zero hx (pow_ne_zero 2 hm0)
  have hu_ord : u.order = 0 := by
    change ordH u = 0
    rw [ordH_div hx (pow_ne_zero 2 hm0), hm2_ord, sub_self]
  obtain ⟨w, hw⟩ := exists_sqrt_of_order_zero hu0 hu_ord
  refine ⟨m * w, ?_⟩
  rw [mul_pow, hw, mul_div_cancel₀ _ (pow_ne_zero 2 hm0)]

private lemma exists_sqrt_neg_one (n : ℕ) : ∃ I : H n, I ^ 2 = -1 := by
  have hne : (-1 : H n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact exists_sq_of_par_zero hne (by rw [ordH_neg_one, par_zero])

private lemma hahn_coeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → H n) (g : Γ n) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private lemma sum_ne_zero_and_ord_of_inj_ord {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → H n)
    (hne : ∃ i ∈ s, f i ≠ 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → ordH (f i) = ordH (f j) → i = j) :
    (∑ i ∈ s, f i) ≠ 0 ∧ ∃ i₀ ∈ s, f i₀ ≠ 0 ∧ ordH (∑ i ∈ s, f i) = ordH (f i₀) := by
  classical
  let s' := s.filter (fun i => f i ≠ 0)
  have hs' : s'.Nonempty := by
    obtain ⟨i, hi, hfi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hfi⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s' (fun i => ordH (f i)) hs'
  have hi₀_s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hfi₀ : f i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  have hcoeff_i₀ : (∑ i ∈ s, f i).coeff (ordH (f i₀)) = (f i₀).leadingCoeff := by
    rw [hahn_coeff_sum, Finset.sum_eq_single i₀]
    · exact (HahnSeries.leadingCoeff_eq (x := f i₀)).symm
    · intro j hjs hji
      by_cases hfj : f j = 0
      · simp [hfj]
      · have hj' : j ∈ s' := Finset.mem_filter.mpr ⟨hjs, hfj⟩
        have hle : ordH (f i₀) ≤ ordH (f j) := hmin j hj'
        have hne_ord : ordH (f i₀) ≠ ordH (f j) := fun heq =>
          hji (hinj i₀ hi₀_s j hjs hfi₀ hfj heq).symm
        exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_ne hle hne_ord)
    · intro hnot; exact absurd hi₀_s hnot
  have hsum_ne : (∑ i ∈ s, f i) ≠ 0 := by
    intro h0
    have hcoeff0 : (∑ i ∈ s, f i).coeff (ordH (f i₀)) = 0 := by rw [h0]; simp
    rw [hcoeff_i₀] at hcoeff0
    exact (HahnSeries.leadingCoeff_ne_zero.mpr hfi₀) hcoeff0
  have hord_eq : ordH (∑ i ∈ s, f i) = ordH (f i₀) := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (by
        rw [hcoeff_i₀]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hfi₀)
    · by_contra hlt
      push Not at hlt
      have hlc_ne : (∑ i ∈ s, f i).coeff (ordH (∑ i ∈ s, f i)) ≠ 0 := by
        dsimp only [ordH]
        rw [← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hsum_ne
      have hzero : (∑ i ∈ s, f i).coeff (ordH (∑ i ∈ s, f i)) = 0 := by
        rw [hahn_coeff_sum]
        refine Finset.sum_eq_zero fun j hjs => ?_
        by_cases hfj : f j = 0
        · simp [hfj]
        · have hj' : j ∈ s' := Finset.mem_filter.mpr ⟨hjs, hfj⟩
          exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt (hmin j hj'))
      exact hlc_ne hzero
  exact ⟨hsum_ne, i₀, hi₀_s, hfi₀, hord_eq⟩

private lemma genT_anisotropic (n : ℕ) (x : Fin n → H n)
    (h : (∑ i : Fin n, genT n i * x i ^ 2) = 0) : x = 0 := by
  by_contra hx
  have hne : ∃ i ∈ (Finset.univ : Finset (Fin n)), genT n i * x i ^ 2 ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_univ i, mul_ne_zero (genT_ne_zero n i) (pow_ne_zero 2 hi)⟩
  have hres := sum_ne_zero_and_ord_of_inj_ord Finset.univ (fun i : Fin n => genT n i * x i ^ 2) hne ?_
  · exact hres.1 h
  · intro i _ j _ hi hj hord
    have hxi : x i ≠ 0 := fun h0 => hi (by simp [h0])
    have hxj : x j ≠ 0 := fun h0 => hj (by simp [h0])
    have hpi : par (ordH (genT n i * x i ^ 2)) = Pi.single i (1 : ZMod 2) := by
      rw [par_mul (genT_ne_zero n i) (pow_ne_zero 2 hxi), par_genT, par_sq hxi, add_zero]
    have hpj : par (ordH (genT n j * x j ^ 2)) = Pi.single j (1 : ZMod 2) := by
      rw [par_mul (genT_ne_zero n j) (pow_ne_zero 2 hxj), par_genT, par_sq hxj, add_zero]
    have heq : (Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2)) =
        (Pi.single (M := fun _ => ZMod 2) j (1 : ZMod 2)) := by
      rw [← hpi, ← hpj, hord]
    by_contra hij
    have hval := congrFun heq i
    simp [hij] at hval

/- ### Section 3: Embedding `FractionRing (MvPolynomial (Fin n) ℚ) →+* H n` -/

private noncomputable def evalR₀ (n : ℕ) : MvPolynomial (Fin n) ℚ →+* H n :=
  MvPolynomial.eval₂Hom ((HahnSeries.C : k →+* H n).comp (algebraMap ℚ k)) (genT n)

private lemma hahn_single_zero_one (n : ℕ) :
    (HahnSeries.single (0 : Γ n) (1 : k) : H n) = 1 :=
  (HahnSeries.C_apply (1 : k)).symm.trans (map_one (HahnSeries.C : k →+* H n))

private lemma genT_pow_eq_single (n : ℕ) (i : Fin n) (d : ℕ) :
    (genT n i) ^ d = HahnSeries.single (d • basisVec n i) (1 : k) := by
  induction d with
  | zero =>
    rw [pow_zero, zero_nsmul, hahn_single_zero_one]
  | succ d ih =>
    rw [pow_succ, ih, genT, HahnSeries.single_mul_single, one_mul, succ_nsmul]

private lemma prod_genT_pow (n : ℕ) (s : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    ∏ i ∈ s, (genT n i) ^ (d i) =
      HahnSeries.single (∑ i ∈ s, (d i) • basisVec n i) (1 : k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, hahn_single_zero_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, genT_pow_eq_single,
      HahnSeries.single_mul_single, one_mul]

private def expVec (n : ℕ) (d : Fin n →₀ ℕ) : Γ n :=
  toLex (fun i : Fin n => (d i : ℤ))

private lemma sum_nsmul_basisVec (n : ℕ) (d : Fin n →₀ ℕ) :
    (∑ i : Fin n, (d i) • basisVec n i) = expVec n d := by
  apply ofLex.injective
  ext j
  rw [ofLex_finset_sum, Finset.sum_apply, expVec, ofLex_toLex]
  rw [Finset.sum_eq_single j]
  · change ((d j : ℤ) * Pi.single (M := fun _ => ℤ) j (1 : ℤ) j) = (d j : ℤ)
    simp
  · intro i _ hij
    change ((d i : ℤ) * Pi.single (M := fun _ => ℤ) i (1 : ℤ) j) = 0
    simp [hij.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma evalR₀_monomial (n : ℕ) (d : Fin n →₀ ℕ) (c : ℚ) :
    evalR₀ n (MvPolynomial.monomial d c) =
      HahnSeries.single (expVec n d) (algebraMap ℚ k c) := by
  rw [evalR₀, MvPolynomial.eval₂Hom_monomial]
  have hprod : d.prod (fun i e => (genT n i) ^ e) = ∏ i : Fin n, (genT n i) ^ (d i) :=
    Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
  rw [hprod, prod_genT_pow, sum_nsmul_basisVec]
  change HahnSeries.C (algebraMap ℚ k c) * HahnSeries.single (expVec n d) (1 : k) = _
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

private lemma expVec_injective (n : ℕ) : Function.Injective (expVec n) := by
  intro d₁ d₂ h
  ext i
  have hi := congrFun (congrArg ofLex h) i
  simp only [expVec, ofLex_toLex] at hi
  exact Int.ofNat.inj hi

private lemma evalR₀_injective (n : ℕ) : Function.Injective (evalR₀ n) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext d₀
  have hcoeff : (evalR₀ n p).coeff (expVec n d₀) = 0 := by rw [hp]; simp
  conv_lhs at hcoeff => rw [p.as_sum, map_sum]
  rw [hahn_coeff_sum] at hcoeff
  have hterm : ∀ d ∈ p.support,
      (evalR₀ n (MvPolynomial.monomial d (MvPolynomial.coeff d p))).coeff (expVec n d₀) =
        if d = d₀ then algebraMap ℚ k (MvPolynomial.coeff d₀ p) else 0 := by
    intro d _
    rw [evalR₀_monomial]
    by_cases hd : d = d₀
    · subst hd; simp
    · have hne : expVec n d ≠ expVec n d₀ := fun heq => hd (expVec_injective n heq)
      simp [hd, HahnSeries.coeff_single_of_ne hne.symm]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  by_cases hd₀ : d₀ ∈ p.support
  · rw [Finset.sum_ite_eq' p.support d₀] at hcoeff
    simp only [hd₀, ↓reduceIte] at hcoeff
    exact (algebraMap ℚ k).injective (hcoeff.trans (map_zero _).symm)
  · exact MvPolynomial.notMem_support_iff.mp hd₀

private noncomputable def embK₀ (n : ℕ) :
    FractionRing (MvPolynomial (Fin n) ℚ) →+* H n :=
  IsFractionRing.lift (evalR₀_injective n)

private lemma embK₀_a₀ (n : ℕ) (i : Fin n) :
    embK₀ n (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
      (MvPolynomial.X i)) = genT n i := by
  rw [embK₀, IsFractionRing.lift_algebraMap, evalR₀, MvPolynomial.eval₂Hom_X']

/- ### Section 4: Part 1 (Anisotropy) and Part 3 (Non-(r+1)-Pfister-Neighbor) -/

private lemma a₀_anisotropic (n : ℕ) :
    let R₀ := MvPolynomial (Fin n) ℚ
    let K₀ := FractionRing R₀
    let a₀ : Fin n → K₀ := fun j => algebraMap R₀ K₀ (MvPolynomial.X j)
    ∀ x : Fin n → K₀, (∑ j : Fin n, a₀ j * x j ^ 2) = 0 → x = 0 := by
  dsimp only
  intro x hx
  have hH : (∑ j : Fin n, genT n j * (embK₀ n (x j)) ^ 2) = 0 := by
    have hmap := congrArg (embK₀ n) hx
    rw [map_sum, map_zero] at hmap
    refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hmap
    rw [map_mul, map_pow, embK₀_a₀]
  have hxH := genT_anisotropic n (fun j => embK₀ n (x j)) hH
  funext j
  exact (embK₀ n).injective ((congrFun hxH j).trans (map_zero _).symm)

private lemma add_two_le_two_pow {r : ℕ} (hr : 3 ≤ r) : r + 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ]
    omega

private lemma not_pfister_neighbor_H (r m : ℕ) (hr : 3 ≤ r) (hlt : 2 ^ r < m + 2)
    (c : H (m + 2)) (hc : c ≠ 0) (u : Fin (r + 1) → H (m + 2))
    (hu : ∀ j : Fin (r + 1), u j ≠ 0)
    (T : (Fin (m + 2) → H (m + 2)) →ₗ[H (m + 2)] ((Fin (r + 1) → Bool) → H (m + 2))) :
    ¬ ∀ x : Fin (m + 2) → H (m + 2),
      (∑ s : Fin (r + 1) → Bool, (∏ j : Fin (r + 1), if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ i : Fin (m + 2), genT (m + 2) i * x i ^ 2 := by
  intro hT
  let n := m + 2
  let P : (Fin (r + 1) → Bool) → H n := fun s => ∏ j : Fin (r + 1), if s j then u j else 1
  have hP_ne : ∀ s, P s ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mpr fun j _ => by split_ifs; exacts [hu j, one_ne_zero]
  let v : Fin (r + 1) → (Fin n → ZMod 2) := fun j => par (ordH (u j))
  have hparP : ∀ s : Fin (r + 1) → Bool,
      par (ordH (P s)) = ∑ j : Fin (r + 1), (if s j then (1 : ZMod 2) else 0) • v j := by
    intro s
    rw [ordH_prod Finset.univ _ (fun j _ => by split_ifs; exacts [hu j, one_ne_zero])]
    have hpar_sum : ∀ (t : Finset (Fin (r + 1))) (g : Fin (r + 1) → Γ n),
        par (∑ j ∈ t, g j) = ∑ j ∈ t, par (g j) := by
      intro t g
      classical
      induction t using Finset.induction_on with
      | empty => simp [par_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, par_add, ih]
    rw [hpar_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : s j = true
    · simp [hs, v]
    · simp [hs, ordH_one, par_zero]
  by_cases hind : LinearIndependent (ZMod 2) v
  · let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
    have hparP_mem : ∀ s, par (ordH (P s)) ∈ W := by
      intro s
      rw [hparP s]
      exact Submodule.sum_mem W fun j _ =>
        Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_range_self j))
    have hparP_inj : Function.Injective (fun s => par (ordH (P s))) := by
      intro s₁ s₂ heq
      dsimp only at heq
      rw [hparP s₁, hparP s₂] at heq
      have hsub : ∑ j : Fin (r + 1), ((if s₁ j then (1 : ZMod 2) else 0) -
          (if s₂ j then (1 : ZMod 2) else 0)) • v j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
      have hzero := Fintype.linearIndependent_iff.mp hind _ hsub
      funext j
      have hj := hzero j
      cases h1 : s₁ j <;> cases h2 : s₂ j <;> simp [h1, h2] at hj ⊢
    have he_mem : ∀ i : Fin n, par (ordH c) + Pi.single i (1 : ZMod 2) ∈ W := by
      intro i
      let x : Fin n → H n := Pi.single i 1
      have hrhs : c * ∑ idx : Fin n, genT n idx * x idx ^ 2 = c * genT n i := by
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [x]
        · intro idx _ hmi; simp [x, hmi]
        · intro h; exact absurd (Finset.mem_univ i) h
      have heq := hT x
      rw [hrhs] at heq
      have hca_ne : c * genT n i ≠ 0 := mul_ne_zero hc (genT_ne_zero n i)
      have hne : ∃ s ∈ (Finset.univ : Finset (Fin (r + 1) → Bool)), P s * (T x s) ^ 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ s : Fin (r + 1) → Bool, P s * (T x s) ^ 2 = 0 :=
          Finset.sum_eq_zero fun s _ => hall s (Finset.mem_univ s)
        rw [hsum0] at heq
        exact hca_ne heq.symm
      have hres := sum_ne_zero_and_ord_of_inj_ord Finset.univ
        (fun s : Fin (r + 1) → Bool => P s * (T x s) ^ 2) hne (by
          intro s₁ _ s₂ _ h1 h2 hord
          have ht1 : T x s₁ ≠ 0 := fun h0 => h1 (by simp [h0])
          have ht2 : T x s₂ ≠ 0 := fun h0 => h2 (by simp [h0])
          apply hparP_inj
          have hp1 : par (ordH (P s₁ * (T x s₁) ^ 2)) = par (ordH (P s₁)) := by
            rw [par_mul (hP_ne s₁) (pow_ne_zero 2 ht1), par_sq ht1, add_zero]
          have hp2 : par (ordH (P s₂ * (T x s₂) ^ 2)) = par (ordH (P s₂)) := by
            rw [par_mul (hP_ne s₂) (pow_ne_zero 2 ht2), par_sq ht2, add_zero]
          dsimp only
          rw [← hp1, ← hp2, hord])
      obtain ⟨_, s₀, _, hs₀_ne, hs₀_ord⟩ := hres
      have ht0 : T x s₀ ≠ 0 := fun h0 => hs₀_ne (by simp [h0])
      rw [heq] at hs₀_ord
      have hpar_eq : par (ordH c) + Pi.single i (1 : ZMod 2) = par (ordH (P s₀)) := by
        calc par (ordH c) + Pi.single i (1 : ZMod 2)
            = par (ordH (c * genT n i)) := by rw [par_mul hc (genT_ne_zero n i), par_genT]
          _ = par (ordH (P s₀ * (T x s₀) ^ 2)) := by rw [hs₀_ord]
          _ = par (ordH (P s₀)) := by rw [par_mul (hP_ne s₀) (pow_ne_zero 2 ht0), par_sq ht0, add_zero]
      rw [hpar_eq]
      exact hparP_mem s₀
    let w : Fin (m + 1) → (Fin n → ZMod 2) :=
      fun i => Pi.single i.castSucc 1 - Pi.single (Fin.last (m + 1)) 1
    have hw_mem : ∀ i : Fin (m + 1), w i ∈ W := by
      intro i
      have hsub := W.sub_mem (he_mem i.castSucc) (he_mem (Fin.last (m + 1)))
      simpa [w] using hsub
    have hw_ind : LinearIndependent (ZMod 2) w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hval := congrFun hg i.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, Pi.sub_apply] at hval
      have hnelast : (i.castSucc : Fin n) ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
      rw [Finset.sum_eq_single i] at hval
      · simp [hnelast] at hval; exact hval
      · intro j _ hji
        have hne : (i.castSucc : Fin n) ≠ j.castSucc := fun h => hji (Fin.castSucc_inj.mp h).symm
        simp [hne, hnelast]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hm1_le : m + 1 ≤ Module.finrank (ZMod 2) W := by
      let wW : Fin (m + 1) → W := fun i => ⟨w i, hw_mem i⟩
      have hwW_ind : LinearIndependent (ZMod 2) wW := LinearIndependent.of_comp W.subtype hw_ind
      simpa using hwW_ind.fintype_card_le_finrank
    have hW_le : Module.finrank (ZMod 2) W ≤ r + 1 := by
      have hle := finrank_span_le_card (R := ZMod 2) (Set.range v)
      calc Module.finrank (ZMod 2) W ≤ (Set.range v).toFinset.card := by
            simpa [W, Set.toFinset_card] using hle
        _ ≤ Fintype.card (Fin (r + 1)) := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = r + 1 := by simp
    have hpow := add_two_le_two_pow hr
    omega
  · rw [Fintype.linearIndependent_iff] at hind
    push Not at hind
    obtain ⟨g, hg_sum, j₀, hj₀⟩ := hind
    let S : Fin (r + 1) → Bool := fun j => decide (g j ≠ 0)
    have hSj₀ : S j₀ = true := decide_eq_true hj₀
    let flip : (Fin (r + 1) → Bool) → (Fin (r + 1) → Bool) := fun s j => xor (s j) (S j)
    have hflip_inv : ∀ s, flip (flip s) = s := by
      intro s; funext j; simp only [flip]; cases s j <;> cases S j <;> rfl
    have hflip_j₀ : ∀ s, flip s j₀ = !s j₀ := by
      intro s; simp [flip, hSj₀]
    have hpar_ratio : ∀ s : Fin (r + 1) → Bool, par (ordH (P (flip s) / P s)) = 0 := by
      intro s
      rw [ordH_div (hP_ne (flip s)) (hP_ne s), sub_eq_add_neg, par_add, par_neg,
        hparP (flip s), hparP s, ← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin (r + 1),
          (if flip s j then (1 : ZMod 2) else 0) • v j +
            (if s j then (1 : ZMod 2) else 0) • v j = g j • v j := by
        intro j
        rw [← add_smul]
        congr 1
        by_cases hgj : g j = 0
        · have hSj : S j = false := decide_eq_false (not_not.mpr hgj)
          have hfj : flip s j = s j := by simp [flip, hSj]
          rw [hfj, hgj]
          cases s j <;> decide
        · have hgj1 : g j = 1 := (zmod2_eq_zero_or_one (g j)).resolve_left hgj
          have hSj : S j = true := decide_eq_true hgj
          have hfj : flip s j = !s j := by simp [flip, hSj]
          rw [hfj, hgj1]
          cases s j <;> decide
      simp_rw [hterm]
      exact hg_sum
    have hsq_ratio : ∀ s, ∃ q : H n, q ^ 2 = P (flip s) / P s := fun s =>
      exists_sq_of_par_zero (div_ne_zero (hP_ne (flip s)) (hP_ne s)) (hpar_ratio s)
    choose q hq using hsq_ratio
    obtain ⟨I, hI⟩ := exists_sqrt_neg_one n
    let Half := {s : Fin (r + 1) → Bool // s j₀ = false}
    have hcard_half : Fintype.card Half = 2 ^ r := by
      let eHalf : Half ≃ ({j : Fin (r + 1) // j ≠ j₀} → Bool) :=
        { toFun := fun s j => s.1 j.1
          invFun := fun f => ⟨fun j => if h : j = j₀ then false else f ⟨j, h⟩, by simp⟩
          left_inv := fun ⟨s, hs⟩ => Subtype.ext (funext fun j => by
            by_cases h : j = j₀
            · subst h; simp [hs]
            · simp [h])
          right_inv := fun f => funext fun ⟨j, hj⟩ => by simp [hj] }
      rw [Fintype.card_congr eHalf, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
      simp
    have hL_exists : ∃ L : (Half → H n) →ₗ[H n] ((Fin (r + 1) → Bool) → H n),
        Function.Injective L ∧ ∀ y : Half → H n, ∑ s : Fin (r + 1) → Bool, P s * (L y s) ^ 2 = 0 := by
      let L : (Half → H n) →ₗ[H n] ((Fin (r + 1) → Bool) → H n) :=
        { toFun := fun y s =>
            if hs : s j₀ = false then y ⟨s, hs⟩
            else I * q s * y ⟨flip s, by rw [hflip_j₀]; cases h : s j₀ <;> simp_all⟩
          map_add' := fun y₁ y₂ => by
            funext s
            by_cases hs : s j₀ = false
            · simp only [Pi.add_apply, dif_pos hs]
            · simp only [Pi.add_apply, dif_neg hs]; ring
          map_smul' := fun a y => by
            funext s
            by_cases hs : s j₀ = false
            · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos hs]
            · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg hs]; ring }
      have hL_inj : Function.Injective L := by
        intro y₁ y₂ heq
        funext ⟨s, hs⟩
        have := congrFun heq s
        simpa [L, hs] using this
      have hL_iso : ∀ y : Half → H n, ∑ s : Fin (r + 1) → Bool, P s * (L y s) ^ 2 = 0 := by
        intro y
        let S0 := Finset.univ.filter (fun s : Fin (r + 1) → Bool => s j₀ = false)
        let S1 := Finset.univ.filter (fun s : Fin (r + 1) → Bool => s j₀ = true)
        have hsplit : ∑ s : Fin (r + 1) → Bool, P s * (L y s) ^ 2 =
            (∑ s ∈ S0, P s * (L y s) ^ 2) + ∑ s ∈ S1, P s * (L y s) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun s : Fin (r + 1) → Bool => s j₀ = false)]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext s; simp [S1]
        rw [hsplit]
        have hS1 : ∑ s ∈ S1, P s * (L y s) ^ 2 = ∑ s ∈ S0, P (flip s) * (L y (flip s)) ^ 2 := by
          refine Finset.sum_bij (fun s _ => flip s) ?_ ?_ ?_ ?_
          · intro s hs
            simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            rw [hflip_j₀, hs]; rfl
          · intro s₁ _ s₂ _ h; rw [← hflip_inv s₁, ← hflip_inv s₂, h]
          · intro s hs
            refine ⟨flip s, ?_, hflip_inv s⟩
            simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            rw [hflip_j₀, hs]; rfl
          · intro s _; rw [hflip_inv]
        rw [hS1, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs0 : s j₀ = false := (Finset.mem_filter.mp hs).2
        have hfs1 : flip s j₀ = true := by rw [hflip_j₀, hs0]; rfl
        have hfs_ne : ¬ flip s j₀ = false := by rw [hfs1]; decide
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hs0, dif_neg hfs_ne]
        have hflip_sub : (⟨flip (flip s), by rw [hflip_j₀]; cases h : flip s j₀ <;> simp_all⟩ : Half) =
            ⟨s, hs0⟩ := Subtype.ext (hflip_inv s)
        rw [hflip_sub]
        have hrs : (q (flip s)) ^ 2 = P s / P (flip s) := by
          have := hq (flip s)
          rwa [hflip_inv] at this
        calc P s * (y ⟨s, hs0⟩) ^ 2 + P (flip s) * (I * q (flip s) * y ⟨s, hs0⟩) ^ 2
            = P s * (y ⟨s, hs0⟩) ^ 2 + P (flip s) * (I ^ 2 * (q (flip s)) ^ 2) * (y ⟨s, hs0⟩) ^ 2 := by ring
          _ = P s * (y ⟨s, hs0⟩) ^ 2 + P (flip s) * ((-1) * (P s / P (flip s))) * (y ⟨s, hs0⟩) ^ 2 := by
              rw [hI, hrs]
          _ = 0 := by field_simp [hP_ne (flip s)]; ring
      exact ⟨L, hL_inj, hL_iso⟩
    obtain ⟨L, hL_inj, hL_iso⟩ := hL_exists
    have hT_inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hTx : T x = 0 := LinearMap.mem_ker.mp hx
      have heq := hT x
      rw [hTx] at heq
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Finset.sum_const_zero] at heq
      have hsum0 : ∑ i : Fin n, genT n i * x i ^ 2 = 0 := (mul_eq_zero.mp heq.symm).resolve_left hc
      exact genT_anisotropic n x hsum0
    have hdimT : Module.finrank (H n) (LinearMap.range T) = n := by
      rw [LinearMap.finrank_range_of_inj hT_inj, Module.finrank_pi, Fintype.card_fin]
    have hdimL : Module.finrank (H n) (LinearMap.range L) = 2 ^ r := by
      rw [LinearMap.finrank_range_of_inj hL_inj, Module.finrank_pi, hcard_half]
    have hdim_amb : Module.finrank (H n) ((Fin (r + 1) → Bool) → H n) = 2 ^ (r + 1) := by
      rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsup_le : Module.finrank (H n) ↥(LinearMap.range T ⊔ LinearMap.range L) ≤ 2 ^ (r + 1) := by
      rw [← hdim_amb]; exact Submodule.finrank_le _
    have hinf_pos : 0 < Module.finrank (H n) ↥(LinearMap.range T ⊓ LinearMap.range L) := by
      have hadd : Module.finrank (H n) ↥(LinearMap.range T ⊔ LinearMap.range L) +
          Module.finrank (H n) ↥(LinearMap.range T ⊓ LinearMap.range L) =
          Module.finrank (H n) ↥(LinearMap.range T) + Module.finrank (H n) ↥(LinearMap.range L) :=
        Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) (LinearMap.range L)
      rw [hdimT, hdimL] at hadd
      have h2r1 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
      omega
    have hinf_nontriv : (LinearMap.range T ⊓ LinearMap.range L) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      omega
    have hinf_exists : ∃ z ∈ LinearMap.range T ⊓ LinearMap.range L, z ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hinf_nontriv
      rw [Submodule.eq_bot_iff]
      exact hall
    obtain ⟨z, hz_mem, hz_ne⟩ := hinf_exists
    obtain ⟨⟨x, hx_eq⟩, ⟨y, hy_eq⟩⟩ := hz_mem
    have hx_ne : x ≠ 0 := by
      intro hx0; apply hz_ne; rw [← hx_eq, hx0, map_zero]
    have h0 := hT x
    rw [hx_eq, ← hy_eq, hL_iso y] at h0
    have hsum0 : ∑ i : Fin n, genT n i * x i ^ 2 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hc
    exact hx_ne (genT_anisotropic n x hsum0)

private lemma not_pfister_neighbor_K₀ (r m : ℕ) (hr : 3 ≤ r) (hlt : 2 ^ r < m + 2) :
    let R₀ := MvPolynomial (Fin (m + 2)) ℚ
    let K₀ := FractionRing R₀
    let a₀ : Fin (m + 2) → K₀ := fun j => algebraMap R₀ K₀ (MvPolynomial.X j)
    ∀ c : K₀, c ≠ 0 → ∀ u : Fin (r + 1) → K₀, (∀ j, u j ≠ 0) →
      ∀ T : (Fin (m + 2) → K₀) →ₗ[K₀] ((Fin (r + 1) → Bool) → K₀),
        ¬ ∀ x, (∑ s, (∏ j, if s j then u j else 1) * (T x s) ^ 2) = c * ∑ i, a₀ i * x i ^ 2 := by
  dsimp only
  set n := m + 2
  set R₀ := MvPolynomial (Fin n) ℚ
  set K₀ := FractionRing R₀
  let a₀ : Fin n → K₀ := fun j => algebraMap R₀ K₀ (MvPolynomial.X j)
  intro c hc u hu T hT
  let P₀ : (Fin (r + 1) → Bool) → K₀ := fun s => ∏ j : Fin (r + 1), if s j then u j else 1
  let M : Fin n → (Fin (r + 1) → Bool) → K₀ := fun i s => T (Pi.single i 1) s
  have h2K₀ : (2 : K₀) ≠ 0 := by
    have : NeZero (2 : K₀) := NeZero.nat_of_injective (n := 2) (algebraMap ℚ K₀).injective
    exact NeZero.ne (2 : K₀)
  have hgram : ∀ i j : Fin n,
      (∑ s : Fin (r + 1) → Bool, P₀ s * M i s * M j s) = if i = j then c * a₀ i else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hi := hT (Pi.single i 1)
      have hrhs : c * ∑ idx : Fin n, a₀ idx * (Pi.single (M := fun _ => K₀) i 1 idx) ^ 2 = c * a₀ i := by
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro idx _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hrhs] at hi
      refine (Finset.sum_congr rfl fun s _ => ?_).trans hi
      dsimp [P₀, M]
      ring
    · simp only [hij, ↓reduceIte]
      let vi : Fin n → K₀ := Pi.single i 1
      let vj : Fin n → K₀ := Pi.single j 1
      have hi := hT vi
      have hj := hT vj
      have hij_eq := hT (vi + vj)
      have hsingle : ∀ idx : Fin n, (vi + vj) idx ^ 2 = (vi idx) ^ 2 + (vj idx) ^ 2 := by
        intro idx
        by_cases h1 : idx = i
        · subst h1; simp [vi, vj, hij]
        · by_cases h2 : idx = j
          · subst h2; simp [vi, vj, h1]
          · simp [vi, vj, h1, h2]
      have hrhs_add :
          c * ∑ idx : Fin n, a₀ idx * ((vi + vj) idx) ^ 2 =
            c * (∑ idx : Fin n, a₀ idx * (vi idx) ^ 2) +
              c * (∑ idx : Fin n, a₀ idx * (vj idx) ^ 2) := by
        simp_rw [hsingle, mul_add, Finset.sum_add_distrib, mul_add]
      rw [hrhs_add, ← hi, ← hj] at hij_eq
      have hlhs_add :
          ∑ s : Fin (r + 1) → Bool, P₀ s * (T (vi + vj) s) ^ 2 =
            (∑ s : Fin (r + 1) → Bool, P₀ s * (M i s) ^ 2) +
              (∑ s : Fin (r + 1) → Bool, P₀ s * (M j s) ^ 2) +
              2 * ∑ s : Fin (r + 1) → Bool, P₀ s * M i s * M j s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hlin : T (vi + vj) s = M i s + M j s := by
          simp [M, vi, vj, map_add]
        rw [hlin]
        ring
      have h2sum : (2 : K₀) * ∑ s : Fin (r + 1) → Bool, P₀ s * M i s * M j s = 0 := by
        linear_combination (hlhs_add.symm.trans hij_eq)
      exact (mul_eq_zero.mp h2sum).resolve_left h2K₀
  let φ := embK₀ n
  let TH : (Fin n → H n) →ₗ[H n] ((Fin (r + 1) → Bool) → H n) :=
    { toFun := fun x s => ∑ i : Fin n, φ (M i s) * x i
      map_add' := fun x y => by
        funext s; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun d x => by
        funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hcH : φ c ≠ 0 := fun h => hc (φ.injective (h.trans (map_zero φ).symm))
  have huH : ∀ j : Fin (r + 1), φ (u j) ≠ 0 :=
    fun j h => hu j (φ.injective (h.trans (map_zero φ).symm))
  apply not_pfister_neighbor_H r m hr hlt (φ c) hcH (fun j => φ (u j)) huH TH
  intro x
  let PH : (Fin (r + 1) → Bool) → H n := fun s => ∏ j : Fin (r + 1), if s j then φ (u j) else 1
  have hPH : ∀ s, PH s = φ (P₀ s) := by
    intro s
    dsimp [PH, P₀]
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hgramH : ∀ i j : Fin n,
      (∑ s : Fin (r + 1) → Bool, PH s * φ (M i s) * φ (M j s)) =
        if i = j then φ c * genT n i else 0 := by
    intro i j
    have hmap := congrArg φ (hgram i j)
    rw [map_sum] at hmap
    have hlhs : (∑ s : Fin (r + 1) → Bool, PH s * φ (M i s) * φ (M j s)) =
        ∑ s : Fin (r + 1) → Bool, φ (P₀ s * M i s * M j s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hPH s, map_mul, map_mul]
    rw [hlhs, hmap]
    split_ifs
    · rw [map_mul, embK₀_a₀]
    · rw [map_zero]
  change (∑ s : Fin (r + 1) → Bool, PH s * (∑ i : Fin n, φ (M i s) * x i) ^ 2) =
    φ c * ∑ i : Fin n, genT n i * x i ^ 2
  have hexpand : ∀ s : Fin (r + 1) → Bool,
      PH s * (∑ i : Fin n, φ (M i s) * x i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (PH s * φ (M i s) * φ (M j s)) * (x i * x j) := by
    intro s
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap2 : ∀ i : Fin n,
      (∑ s : Fin (r + 1) → Bool, ∑ j : Fin n, (PH s * φ (M i s) * φ (M j s)) * (x i * x j)) =
        ∑ j : Fin n, (∑ s : Fin (r + 1) → Bool, PH s * φ (M i s) * φ (M j s)) * (x i * x j) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
  simp_rw [hswap2, hgramH]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji; simp [Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/- ### Section 5: Explicit Twisted Clifford Algebra `TwistedCl` and `NoZeroDivisors` -/

section TwistedClifford

variable (n : ℕ)

private abbrev K₀ (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℚ)

private noncomputable def a₀ (n : ℕ) (i : Fin n) : K₀ n :=
  algebraMap (MvPolynomial (Fin n) ℚ) (K₀ n) (MvPolynomial.X i)

private lemma a₀_ne_zero (i : Fin n) : a₀ n i ≠ 0 := by
  intro h
  have hH := congrArg (embK₀ n) h
  rw [a₀, embK₀_a₀, map_zero] at hH
  exact genT_ne_zero n i hH

private abbrev Mask (n : ℕ) := Fin n → Bool

private def maskXor {n : ℕ} (s t : Mask n) : Mask n := fun i => xor (s i) (t i)
private def maskZero (n : ℕ) : Mask n := fun _ => false
private def maskSingle {n : ℕ} (i : Fin n) : Mask n := fun j => decide (j = i)

private lemma maskXor_zero_left {n : ℕ} (s : Mask n) : maskXor (maskZero n) s = s := by
  funext i; simp [maskXor, maskZero]

private lemma maskXor_zero_right {n : ℕ} (s : Mask n) : maskXor s (maskZero n) = s := by
  funext i; simp [maskXor, maskZero]

private lemma maskXor_self {n : ℕ} (s : Mask n) : maskXor s s = maskZero n := by
  funext i; simp [maskXor, maskZero]

private lemma maskXor_assoc {n : ℕ} (s t u : Mask n) :
    maskXor (maskXor s t) u = maskXor s (maskXor t u) := by
  funext i; simp only [maskXor]; cases s i <;> cases t i <;> cases u i <;> rfl

private lemma maskXor_comm {n : ℕ} (s t : Mask n) : maskXor s t = maskXor t s := by
  funext i; simp only [maskXor]; cases s i <;> cases t i <;> rfl

private noncomputable def signFactor {n : ℕ} (s t : Mask n) : K₀ n :=
  ∏ p : Fin n × Fin n, if p.2 < p.1 ∧ s p.1 = true ∧ t p.2 = true then (-1 : K₀ n) else 1

private noncomputable def diagFactor {n : ℕ} (s t : Mask n) : K₀ n :=
  ∏ i : Fin n, if s i = true ∧ t i = true then a₀ n i else 1

private noncomputable def twCoeff {n : ℕ} (s t : Mask n) : K₀ n :=
  signFactor s t * diagFactor s t

private lemma signFactor_ne_zero {n : ℕ} (s t : Mask n) : signFactor s t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => by
    split_ifs
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero

private lemma diagFactor_ne_zero {n : ℕ} (s t : Mask n) : diagFactor s t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => by
    split_ifs
    · exact a₀_ne_zero n i
    · exact one_ne_zero

private lemma twCoeff_ne_zero {n : ℕ} (s t : Mask n) : twCoeff s t ≠ 0 :=
  mul_ne_zero (signFactor_ne_zero s t) (diagFactor_ne_zero s t)

private lemma twCoeff_zero_left {n : ℕ} (t : Mask n) : twCoeff (maskZero n) t = 1 := by
  simp [twCoeff, signFactor, diagFactor, maskZero]

private lemma twCoeff_zero_right {n : ℕ} (s : Mask n) : twCoeff s (maskZero n) = 1 := by
  simp [twCoeff, signFactor, diagFactor, maskZero]

private lemma sign_bool_cocycle {n : ℕ} (b₁ b₂ b₃ b₄ : Bool) :
    (if b₁ = true ∧ b₃ = true then (-1 : K₀ n) else 1) *
      (if (xor b₁ b₂) = true ∧ b₄ = true then (-1 : K₀ n) else 1) =
    (if b₁ = true ∧ (xor b₃ b₄) = true then (-1 : K₀ n) else 1) *
      (if b₂ = true ∧ b₄ = true then (-1 : K₀ n) else 1) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp

private lemma diag_bool_cocycle {n : ℕ} (c : K₀ n) (b₁ b₂ b₃ : Bool) :
    (if b₁ = true ∧ b₂ = true then c else 1) *
      (if (xor b₁ b₂) = true ∧ b₃ = true then c else 1) =
    (if b₁ = true ∧ (xor b₂ b₃) = true then c else 1) *
      (if b₂ = true ∧ b₃ = true then c else 1) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp

private lemma signFactor_cocycle {n : ℕ} (s t u : Mask n) :
    signFactor s t * signFactor (maskXor s t) u = signFactor s (maskXor t u) * signFactor t u := by
  simp only [signFactor, ← Finset.prod_mul_distrib, maskXor]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hlt : p.2 < p.1
  · simp only [hlt, true_and]
    exact sign_bool_cocycle (s p.1) (t p.1) (t p.2) (u p.2)
  · simp [hlt]

private lemma diagFactor_cocycle {n : ℕ} (s t u : Mask n) :
    diagFactor s t * diagFactor (maskXor s t) u = diagFactor s (maskXor t u) * diagFactor t u := by
  simp only [diagFactor, ← Finset.prod_mul_distrib, maskXor]
  refine Finset.prod_congr rfl fun i _ => diag_bool_cocycle (a₀ n i) (s i) (t i) (u i)

private lemma twCoeff_cocycle {n : ℕ} (s t u : Mask n) :
    twCoeff s t * twCoeff (maskXor s t) u = twCoeff s (maskXor t u) * twCoeff t u := by
  simp only [twCoeff]
  calc signFactor s t * diagFactor s t * (signFactor (maskXor s t) u * diagFactor (maskXor s t) u)
      = (signFactor s t * signFactor (maskXor s t) u) * (diagFactor s t * diagFactor (maskXor s t) u) := by ring
    _ = (signFactor s (maskXor t u) * signFactor t u) * (diagFactor s (maskXor t u) * diagFactor t u) := by
        rw [signFactor_cocycle, diagFactor_cocycle]
    _ = signFactor s (maskXor t u) * diagFactor s (maskXor t u) * (signFactor t u * diagFactor t u) := by ring

private structure TwistedCl (n : ℕ) where
  coeff : Mask n → K₀ n

private lemma TwistedCl.ext {n : ℕ} {x y : TwistedCl n} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable def twZero (n : ℕ) : TwistedCl n := ⟨fun _ => 0⟩
private noncomputable def twOne (n : ℕ) : TwistedCl n := ⟨fun s => if s = maskZero n then 1 else 0⟩
private noncomputable def twAdd {n : ℕ} (x y : TwistedCl n) : TwistedCl n := ⟨fun s => x.coeff s + y.coeff s⟩
private noncomputable def twNeg {n : ℕ} (x : TwistedCl n) : TwistedCl n := ⟨fun s => -x.coeff s⟩
private noncomputable def twSmul {n : ℕ} (c : K₀ n) (x : TwistedCl n) : TwistedCl n := ⟨fun s => c * x.coeff s⟩
private noncomputable def twMul {n : ℕ} (x y : TwistedCl n) : TwistedCl n :=
  ⟨fun r => ∑ s : Mask n, twCoeff s (maskXor s r) * x.coeff s * y.coeff (maskXor s r)⟩

private lemma twMul_assoc {n : ℕ} (x y z : TwistedCl n) :
    twMul (twMul x y) z = twMul x (twMul y z) := by
  apply TwistedCl.ext; funext r
  simp only [twMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_bij (fun p _ => maskXor s p) (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ h => by
      have := congrArg (maskXor s) h
      simpa [← maskXor_assoc, maskXor_self, maskXor_zero_left] using this)
    (fun t _ => ⟨maskXor s t, Finset.mem_univ _, by
      rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]⟩)
    (fun p _ => ?_)
  have h1 : maskXor (maskXor s p) (maskXor s r) = maskXor p r := by
    rw [maskXor_assoc, ← maskXor_assoc p s r, maskXor_comm p s, maskXor_assoc s p r,
      ← maskXor_assoc s s, maskXor_self, maskXor_zero_left]
  rw [h1]
  have h2 : maskXor s (maskXor s p) = p := by
    rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
  have hcoc := twCoeff_cocycle s (maskXor s p) (maskXor p r)
  rw [h2] at hcoc
  have h3 : maskXor (maskXor s p) (maskXor p r) = maskXor s r := by
    rw [maskXor_assoc, ← maskXor_assoc p p r, maskXor_self, maskXor_zero_left]
  rw [h3] at hcoc
  calc twCoeff p (maskXor p r) * (twCoeff s (maskXor s p) * x.coeff s * y.coeff (maskXor s p)) *
          z.coeff (maskXor p r)
      = (twCoeff s (maskXor s p) * twCoeff p (maskXor p r)) *
          (x.coeff s * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by ring
    _ = (twCoeff s (maskXor s r) * twCoeff (maskXor s p) (maskXor p r)) *
          (x.coeff s * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by rw [hcoc]
    _ = twCoeff s (maskXor s r) * x.coeff s *
          (twCoeff (maskXor s p) (maskXor p r) * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by ring

private noncomputable instance : Ring (TwistedCl n) where
  add := twAdd
  add_assoc x y z := TwistedCl.ext (funext fun s => add_assoc _ _ _)
  zero := twZero n
  zero_add x := TwistedCl.ext (funext fun s => zero_add _)
  add_zero x := TwistedCl.ext (funext fun s => add_zero _)
  nsmul k x := ⟨fun s => (k : K₀ n) * x.coeff s⟩
  nsmul_zero x := TwistedCl.ext (funext fun s => by
    show ((0 : ℕ) : K₀ n) * x.coeff s = (twZero n).coeff s
    simp [twZero])
  nsmul_succ k x := TwistedCl.ext (funext fun s => by
    show ((k + 1 : ℕ) : K₀ n) * x.coeff s = (k : K₀ n) * x.coeff s + x.coeff s
    push_cast; ring)
  neg := twNeg
  sub x y := ⟨fun s => x.coeff s - y.coeff s⟩
  sub_eq_add_neg x y := TwistedCl.ext (funext fun s => sub_eq_add_neg _ _)
  zsmul k x := ⟨fun s => (k : K₀ n) * x.coeff s⟩
  zsmul_zero' x := TwistedCl.ext (funext fun s => by
    show ((0 : ℤ) : K₀ n) * x.coeff s = (twZero n).coeff s
    simp [twZero])
  zsmul_succ' k x := TwistedCl.ext (funext fun s => by
    show (((k + 1 : ℕ) : ℤ) : K₀ n) * x.coeff s = ((k : ℤ) : K₀ n) * x.coeff s + x.coeff s
    push_cast; ring)
  zsmul_neg' k x := TwistedCl.ext (funext fun s => by
    show (Int.negSucc k : K₀ n) * x.coeff s = -((((k + 1 : ℕ) : ℤ) : K₀ n) * x.coeff s)
    push_cast; ring)
  neg_add_cancel x := TwistedCl.ext (funext fun s => neg_add_cancel _)
  add_comm x y := TwistedCl.ext (funext fun s => add_comm _ _)
  mul := twMul
  mul_assoc := twMul_assoc
  one := twOne n
  one_mul x := TwistedCl.ext (funext fun r => by
    show (twMul (twOne n) x).coeff r = x.coeff r
    dsimp [twMul]
    rw [Finset.sum_eq_single (maskZero n)]
    · simp [twOne, twCoeff_zero_left, maskXor_zero_left]
    · intro s _ hs; simp [twOne, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)
  mul_one x := TwistedCl.ext (funext fun r => by
    show (twMul x (twOne n)).coeff r = x.coeff r
    dsimp [twMul]
    rw [Finset.sum_eq_single r]
    · simp [twOne, maskXor_self, twCoeff_zero_right]
    · intro s _ hsr
      have hne : maskXor s r ≠ maskZero n := by
        intro h
        apply hsr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left, maskXor_zero_right] at this
        exact this.symm
      simp [twOne, hne]
    · intro h; exact absurd (Finset.mem_univ _) h)
  left_distrib x y z := TwistedCl.ext (funext fun r => by
    show (twMul x (twAdd y z)).coeff r = (twAdd (twMul x y) (twMul x z)).coeff r
    simp only [twMul, twAdd, mul_add, Finset.sum_add_distrib])
  right_distrib x y z := TwistedCl.ext (funext fun r => by
    show (twMul (twAdd x y) z).coeff r = (twAdd (twMul x z) (twMul y z)).coeff r
    simp only [twMul, twAdd, mul_add, add_mul, Finset.sum_add_distrib])
  zero_mul x := TwistedCl.ext (funext fun r => by
    show (twMul (twZero n) x).coeff r = (twZero n).coeff r
    simp only [twMul, twZero, mul_zero, zero_mul, Finset.sum_const_zero])
  mul_zero x := TwistedCl.ext (funext fun r => by
    show (twMul x (twZero n)).coeff r = (twZero n).coeff r
    simp only [twMul, twZero, mul_zero, Finset.sum_const_zero])

private lemma tw_zero_coeff {n : ℕ} (s : Mask n) : (0 : TwistedCl n).coeff s = 0 := rfl
private lemma tw_one_coeff {n : ℕ} (s : Mask n) :
    (1 : TwistedCl n).coeff s = if s = maskZero n then 1 else 0 := rfl
private lemma tw_add_coeff {n : ℕ} (x y : TwistedCl n) (s : Mask n) :
    (x + y).coeff s = x.coeff s + y.coeff s := rfl
private lemma tw_mul_coeff {n : ℕ} (x y : TwistedCl n) (r : Mask n) :
    (x * y).coeff r = ∑ s : Mask n, twCoeff s (maskXor s r) * x.coeff s * y.coeff (maskXor s r) :=
  rfl

private noncomputable instance : Algebra (K₀ n) (TwistedCl n) where
  algebraMap :=
    { toFun := fun c => twSmul c (1 : TwistedCl n)
      map_one' := TwistedCl.ext (funext fun s => by simp [twSmul, tw_one_coeff])
      map_mul' := fun c₁ c₂ => TwistedCl.ext (funext fun r => by
        rw [tw_mul_coeff, Finset.sum_eq_single (maskZero n)]
        · simp [twSmul, tw_one_coeff, twCoeff_zero_left, maskXor_zero_left]
        · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
        · intro h; exact absurd (Finset.mem_univ _) h)
      map_zero' := TwistedCl.ext (funext fun s => by simp [twSmul, tw_zero_coeff])
      map_add' := fun c₁ c₂ => TwistedCl.ext (funext fun s => by
        simp only [twSmul, tw_add_coeff, tw_one_coeff]; split_ifs <;> ring) }
  smul := twSmul
  commutes' := fun c x => TwistedCl.ext (funext fun r => by
    simp only [tw_mul_coeff]
    rw [Finset.sum_eq_single (maskZero n), Finset.sum_eq_single r]
    · simp [twSmul, tw_one_coeff, twCoeff_zero_left, twCoeff_zero_right,
        maskXor_zero_left, maskXor_self, mul_comm]
    · intro s _ hsr
      have hne : maskXor s r ≠ maskZero n := by
        intro h; apply hsr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left, maskXor_zero_right] at this
        exact this.symm
      simp [twSmul, tw_one_coeff, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)
  smul_def' := fun c x => TwistedCl.ext (funext fun r => by
    change c * x.coeff r = (twSmul c (1 : TwistedCl n) * x).coeff r
    rw [tw_mul_coeff, Finset.sum_eq_single (maskZero n)]
    · simp [twSmul, tw_one_coeff, twCoeff_zero_left, maskXor_zero_left]
    · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)

private lemma tw_smul_coeff {n : ℕ} (c : K₀ n) (x : TwistedCl n) (s : Mask n) :
    (c • x).coeff s = c * x.coeff s := rfl

private lemma tw_sum_coeff {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TwistedCl n) (r : Mask n) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tw_add_coeff, ih]

private noncomputable def twBasis {n : ℕ} (s : Mask n) : TwistedCl n :=
  ⟨fun r => if r = s then 1 else 0⟩

private lemma twBasis_mul {n : ℕ} (s t : Mask n) :
    twBasis s * twBasis t = twCoeff s t • twBasis (maskXor s t) := by
  apply TwistedCl.ext; funext r
  rw [tw_mul_coeff, Finset.sum_eq_single s]
  · by_cases hr : r = maskXor s t
    · subst hr
      have h1 : maskXor s (maskXor s t) = t := by
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
      simp [twBasis, tw_smul_coeff, h1]
    · have hne : maskXor s r ≠ t := by
        intro h; apply hr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left] at this
        exact this
      simp [twBasis, tw_smul_coeff, hr, hne]
  · intro u _ hus; simp [twBasis, hus]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma twBasis_zero (n : ℕ) : twBasis (maskZero n) = (1 : TwistedCl n) := rfl

private lemma twCoeff_single_self {n : ℕ} (i : Fin n) :
    twCoeff (maskSingle i) (maskSingle i) = a₀ n i := by
  have hs : signFactor (maskSingle i) (maskSingle i) = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; obtain ⟨hlt, h1, h2⟩ := h; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    · rfl
  have hd : diagFactor (maskSingle i) (maskSingle i) = a₀ n i := by
    rw [diagFactor, Finset.prod_eq_single i]
    · simp [maskSingle]
    · intro j _ hji; simp [maskSingle, hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [twCoeff, hs, hd, one_mul]

private lemma twCoeff_single_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    twCoeff (maskSingle i) (maskSingle j) = 1 := by
  have hs : signFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; obtain ⟨hlt, h1, h2⟩ := h; rw [h1, h2] at hlt; exact lt_asymm hij hlt
    · rfl
  have hd : diagFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun m _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; exact hij.ne (h.1.symm.trans h.2)
    · rfl
  rw [twCoeff, hs, hd, one_mul]

private lemma twCoeff_single_gt {n : ℕ} {i j : Fin n} (hji : j < i) :
    twCoeff (maskSingle i) (maskSingle j) = -1 := by
  have hs : signFactor (maskSingle i) (maskSingle j) = -1 := by
    rw [signFactor, Finset.prod_eq_single (i, j)]
    · simp [maskSingle, hji]
    · intro p _ hp
      simp only [maskSingle, decide_eq_true_eq]
      split_ifs with h
      · exfalso; exact hp (Prod.ext h.2.1 h.2.2)
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd : diagFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun m _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; exact hji.ne' (h.1.symm.trans h.2)
    · rfl
  rw [twCoeff, hs, hd, mul_one]

private lemma twCoeff_single_ordered {n : ℕ} (s : Mask n) {i : Fin n}
    (hs : ∀ m : Fin n, s m = true → i < m) :
    twCoeff (maskSingle i) s = 1 := by
  have hsign : signFactor (maskSingle i) s = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso
      obtain ⟨hlt, h1, h2⟩ := h
      subst h1
      exact lt_asymm (hs p.2 h2) hlt
    · rfl
  have hdiag : diagFactor (maskSingle i) s = 1 := by
    refine Finset.prod_eq_one fun m _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso
      obtain ⟨h1, h2⟩ := h
      subst h1
      exact lt_irrefl m (hs m h2)
    · rfl
  rw [twCoeff, hsign, hdiag, one_mul]

private noncomputable def ordK {n : ℕ} (x : K₀ n) : Γ n := ordH (embK₀ n x)

private lemma embK₀_ne_zero {n : ℕ} {x : K₀ n} (hx : x ≠ 0) : embK₀ n x ≠ 0 :=
  fun h => hx ((embK₀ n).injective (h.trans (map_zero _).symm))

private lemma ordK_one {n : ℕ} : ordK (1 : K₀ n) = 0 := by
  rw [ordK, map_one, ordH_one]

private lemma ordK_neg_one {n : ℕ} : ordK (-1 : K₀ n) = 0 := by
  rw [ordK, map_neg, map_one, ordH_neg_one]

private lemma ordK_mul {n : ℕ} {x y : K₀ n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordK (x * y) = ordK x + ordK y := by
  rw [ordK, map_mul, ordH_mul (embK₀_ne_zero hx) (embK₀_ne_zero hy)]
  rfl

private lemma ordK_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → K₀ n)
    (hf : ∀ i ∈ s, f i ≠ 0) : ordK (∏ i ∈ s, f i) = ∑ i ∈ s, ordK (f i) := by
  rw [ordK, map_prod, ordH_prod s (fun i => embK₀ n (f i)) (fun i hi => embK₀_ne_zero (hf i hi))]
  rfl

private lemma ordK_a₀ {n : ℕ} (i : Fin n) : ordK (a₀ n i) = basisVec n i := by
  rw [ordK, a₀, embK₀_a₀, ordH, order_genT]

private def maskVec {n : ℕ} (s : Mask n) : Γ n :=
  toLex (fun i : Fin n => if s i then (1 : ℤ) else 0)

private lemma ordK_twCoeff {n : ℕ} (s t : Mask n) :
    ordK (twCoeff s t) = toLex (fun i : Fin n => if s i = true ∧ t i = true then (1 : ℤ) else 0) := by
  rw [twCoeff, ordK_mul (signFactor_ne_zero s t) (diagFactor_ne_zero s t)]
  have hs_ord : ordK (signFactor s t) = 0 := by
    rw [signFactor, ordK_prod Finset.univ _ (fun _ _ => by
      split_ifs; exacts [neg_ne_zero.mpr one_ne_zero, one_ne_zero])]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs
    · exact ordK_neg_one
    · exact ordK_one
  rw [hs_ord, zero_add, diagFactor, ordK_prod Finset.univ _ (fun i _ => by
    split_ifs; exacts [a₀_ne_zero n i, one_ne_zero])]
  apply ofLex.injective
  ext j
  rw [ofLex_finset_sum, Finset.sum_apply, ofLex_toLex]
  rw [Finset.sum_eq_single j]
  · split_ifs with h
    · rw [ordK_a₀]; simp [basisVec]
    · rw [ordK_one]; rfl
  · intro i _ hij
    split_ifs with h
    · rw [ordK_a₀]; simp [basisVec, hij.symm]
    · rw [ordK_one]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma doubled_valuation_add {n : ℕ} (s t : Mask n) :
    2 • ordK (twCoeff s t) + maskVec (maskXor s t) = maskVec s + maskVec t := by
  apply ofLex.injective
  ext i
  rw [ordK_twCoeff]
  change 2 * (if s i = true ∧ t i = true then (1 : ℤ) else 0) +
      (if xor (s i) (t i) = true then (1 : ℤ) else 0) =
    (if s i = true then (1 : ℤ) else 0) + (if t i = true then (1 : ℤ) else 0)
  cases s i <;> cases t i <;> norm_num

private noncomputable def dblVal {n : ℕ} (x : TwistedCl n) (s : Mask n) : Γ n :=
  2 • ordK (x.coeff s) + maskVec s

private lemma par_dblVal {n : ℕ} (x : TwistedCl n) (s : Mask n) :
    par (dblVal x s) = fun i => if s i then (1 : ZMod 2) else 0 := by
  rw [dblVal, par_add, par_two_smul, zero_add]
  ext i
  simp only [par, maskVec, ofLex_toLex]
  cases s i <;> simp

private lemma dblVal_inj {n : ℕ} (x : TwistedCl n) {s₁ s₂ : Mask n}
    (h : dblVal x s₁ = dblVal x s₂) : s₁ = s₂ := by
  have hp := congrArg par h
  rw [par_dblVal, par_dblVal] at hp
  funext i
  have hi := congrFun hp i
  cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp [h1, h2] at hi ⊢

private lemma twistedCl_mul_ne_zero {n : ℕ} {x y : TwistedCl n} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 := by
  classical
  let sx := Finset.univ.filter (fun s : Mask n => x.coeff s ≠ 0)
  let sy := Finset.univ.filter (fun t : Mask n => y.coeff t ≠ 0)
  have hsx : sx.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx; apply TwistedCl.ext; funext s
    by_contra hc
    have hc' : x.coeff s ≠ 0 := hc
    have : s ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩
    rw [h] at this; exact Finset.notMem_empty s this
  have hsy : sy.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hy; apply TwistedCl.ext; funext t
    by_contra hc
    have hc' : y.coeff t ≠ 0 := hc
    have : t ∈ sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩
    rw [h] at this; exact Finset.notMem_empty t this
  obtain ⟨s₀, hs₀, hminx⟩ := Finset.exists_min_image sx (dblVal x) hsx
  obtain ⟨t₀, ht₀, hminy⟩ := Finset.exists_min_image sy (dblVal y) hsy
  have hxs₀ : x.coeff s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  have hyt₀ : y.coeff t₀ ≠ 0 := (Finset.mem_filter.mp ht₀).2
  let r₀ : Mask n := maskXor s₀ t₀
  have hterm_val : ∀ s : Mask n,
      x.coeff s ≠ 0 → y.coeff (maskXor s r₀) ≠ 0 →
      2 • ordK (twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) + maskVec r₀ =
        dblVal x s + dblVal y (maskXor s r₀) := by
    intro s hxs hys
    have hmul_ne : twCoeff s (maskXor s r₀) * x.coeff s ≠ 0 :=
      mul_ne_zero (twCoeff_ne_zero _ _) hxs
    rw [ordK_mul hmul_ne hys, ordK_mul (twCoeff_ne_zero _ _) hxs]
    have hxor_eq : maskXor s (maskXor s r₀) = r₀ := by
      rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
    calc 2 • (ordK (twCoeff s (maskXor s r₀)) + ordK (x.coeff s) + ordK (y.coeff (maskXor s r₀))) +
            maskVec r₀
        = (2 • ordK (twCoeff s (maskXor s r₀)) + maskVec (maskXor s (maskXor s r₀))) +
            2 • ordK (x.coeff s) + 2 • ordK (y.coeff (maskXor s r₀)) := by
          rw [hxor_eq, nsmul_add, nsmul_add]; abel
      _ = (maskVec s + maskVec (maskXor s r₀)) +
            2 • ordK (x.coeff s) + 2 • ordK (y.coeff (maskXor s r₀)) := by
          rw [doubled_valuation_add]
      _ = dblVal x s + dblVal y (maskXor s r₀) := by
          simp only [dblVal]; abel
  have hr₀_s₀ : maskXor s₀ r₀ = t₀ := by
    simp only [r₀, ← maskXor_assoc, maskXor_self, maskXor_zero_left]
  have hterm_s₀_ne : twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (twCoeff_ne_zero _ _) hxs₀) (by rw [hr₀_s₀]; exact hyt₀)
  have hstrict : ∀ s : Mask n, s ≠ s₀ →
      let term := twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)
      term ≠ 0 →
      ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) < ordK term := by
    intro s hne term hterm
    have hxs : x.coeff s ≠ 0 := fun h0 => hterm (by simp [term, h0])
    have hys : y.coeff (maskXor s r₀) ≠ 0 := fun h0 => hterm (by simp [term, h0])
    have hs_mem : s ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩
    have ht_mem : maskXor s r₀ ∈ sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hys⟩
    have hlt_x : dblVal x s₀ < dblVal x s :=
      lt_of_le_of_ne (hminx s hs_mem) (fun h => hne (dblVal_inj x h).symm)
    have hle_y : dblVal y (maskXor s₀ r₀) ≤ dblVal y (maskXor s r₀) := by
      rw [hr₀_s₀]; exact hminy _ ht_mem
    have hlt_sum : dblVal x s₀ + dblVal y (maskXor s₀ r₀) < dblVal x s + dblVal y (maskXor s r₀) :=
      add_lt_add_of_lt_of_le hlt_x hle_y
    rw [← hterm_val s₀ hxs₀ (by rw [hr₀_s₀]; exact hyt₀), ← hterm_val s hxs hys] at hlt_sum
    have h2lt : 2 • ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) <
        2 • ordK term := lt_of_add_lt_add_right hlt_sum
    by_contra hnot
    have hge : ordK term ≤ ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) :=
      le_of_not_gt hnot
    have h2ge : 2 • ordK term ≤ 2 • ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) :=
      nsmul_le_nsmul_right hge 2
    exact not_lt_of_ge h2ge h2lt
  intro hxy0
  have hcoeff0 : (embK₀ n ((x * y).coeff r₀)).coeff
      (ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀))) = 0 := by
    rw [hxy0, tw_zero_coeff, map_zero]; simp
  rw [tw_mul_coeff] at hcoeff0
  have hsum_coe : embK₀ n (∑ s : Mask n, twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) =
      ∑ s : Mask n, embK₀ n (twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) :=
    map_sum (embK₀ n) _ _
  rw [hsum_coe, hahn_coeff_sum, Finset.sum_eq_single s₀] at hcoeff0
  · dsimp only [ordK, ordH] at hcoeff0
    rw [← HahnSeries.leadingCoeff_eq] at hcoeff0
    exact (HahnSeries.leadingCoeff_ne_zero.mpr (embK₀_ne_zero hterm_s₀_ne)) hcoeff0
  · intro s _ hne
    by_cases hterm : twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀) = 0
    · simp [hterm]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (hstrict s hne hterm)
  · intro h; exact absurd (Finset.mem_univ _) h

private instance : NoZeroDivisors (TwistedCl n) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    by_contra h
    push Not at h
    exact twistedCl_mul_ne_zero h.1 h.2 hxy

private noncomputable def twEquiv (n : ℕ) : TwistedCl n ≃ₗ[K₀ n] (Mask n → K₀ n) where
  toFun x := x.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma finrank_twistedCl (n : ℕ) : Module.finrank (K₀ n) (TwistedCl n) = 2 ^ n := by
  rw [(twEquiv n).finrank_eq, Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private noncomputable def twIota (n : ℕ) : (Fin n → K₀ n) →ₗ[K₀ n] TwistedCl n where
  toFun v := ∑ i : Fin n, v i • twBasis (maskSingle i)
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma twIota_mul_self (n : ℕ) (v : Fin n → K₀ n) :
    twIota n v * twIota n v =
      algebraMap (K₀ n) (TwistedCl n) (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n) v) := by
  have hQ : QuadraticMap.weightedSumSquares (K₀ n) (a₀ n) v = ∑ i : Fin n, a₀ n i * v i ^ 2 := by
    simp [QuadraticMap.weightedSumSquares_apply, sq, mul_comm]
  rw [hQ]
  simp only [twIota, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let F : Fin n → Fin n → TwistedCl n := fun i j =>
    (v i * v j * twCoeff (maskSingle i) (maskSingle j)) •
      twBasis (maskXor (maskSingle i) (maskSingle j))
  have hterm : ∀ i j : Fin n,
      (v i • twBasis (maskSingle i)) * (v j • twBasis (maskSingle j)) = F i j := by
    intro i j
    simp only [F]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, twBasis_mul, smul_smul, smul_smul, mul_assoc]
  simp_rw [hterm]
  have h2ne : (2 : K₀ n) ≠ 0 := by
    have : NeZero (2 : K₀ n) := NeZero.nat_of_injective (n := 2) (algebraMap ℚ (K₀ n)).injective
    exact NeZero.ne (2 : K₀ n)
  let S : TwistedCl n := ∑ i : Fin n, ∑ j : Fin n, F i j
  let R : TwistedCl n := algebraMap (K₀ n) (TwistedCl n) (∑ i : Fin n, a₀ n i * v i ^ 2)
  change S = R
  have h2S : (2 : K₀ n) • S = (2 : K₀ n) • R := by
    have hadd : (2 : K₀ n) • S = S + S := by rw [two_smul]
    rw [hadd]
    have hswap : S = ∑ i : Fin n, ∑ j : Fin n, F j i := Finset.sum_comm
    calc S + S
        = (∑ i : Fin n, ∑ j : Fin n, F i j) + (∑ i : Fin n, ∑ j : Fin n, F j i) := by
          conv_rhs => rw [← hswap]
      _ = ∑ i : Fin n, ∑ j : Fin n, (F i j + F j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin n, (2 : K₀ n) • ((a₀ n i * v i ^ 2) • (1 : TwistedCl n)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [F, twCoeff_single_self, maskXor_self, twBasis_zero, ← add_smul, smul_smul]
            congr 1; ring
          · intro j _ hji
            simp only [F]
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · rw [twCoeff_single_gt hlt, twCoeff_single_lt hlt,
                maskXor_comm (maskSingle j) (maskSingle i), ← add_smul]
              have h0 : v i * v j * -1 + v j * v i * 1 = 0 := by ring
              rw [h0, zero_smul]
            · rw [twCoeff_single_lt hgt, twCoeff_single_gt hgt,
                maskXor_comm (maskSingle j) (maskSingle i), ← add_smul]
              have h0 : v i * v j * 1 + v j * v i * -1 = 0 := by ring
              rw [h0, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (2 : K₀ n) • R := by
          rw [← Finset.smul_sum]
          congr 1
          simp only [R, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.algebraMap_eq_smul_one]
  calc S = (2 : K₀ n)⁻¹ • ((2 : K₀ n) • S) := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    _ = (2 : K₀ n)⁻¹ • ((2 : K₀ n) • R) := by rw [h2S]
    _ = R := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]

private noncomputable def phiCl (n : ℕ) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) →ₐ[K₀ n] TwistedCl n :=
  CliffordAlgebra.lift (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n))
    ⟨twIota n, twIota_mul_self n⟩

private noncomputable def listProdCl (n : ℕ) (L : List (Fin n)) :
    CliffordAlgebra (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) :=
  (L.map (fun i => CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n))
    (Pi.single i 1))).prod

private lemma phiCl_single (n : ℕ) (i : Fin n) :
    phiCl n (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1)) =
      twBasis (maskSingle i) := by
  rw [phiCl, CliffordAlgebra.lift_ι_apply]
  simp only [twIota, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma phiCl_listProd (n : ℕ) :
    ∀ L : List (Fin n), L.Pairwise (· < ·) →
      phiCl n (listProdCl n L) = twBasis (fun i => decide (i ∈ L))
  | [], _ => by
    simp only [listProdCl, List.map_nil, List.prod_nil, map_one]
    exact (twBasis_zero n).symm
  | i :: rest, hpair => by
    have hgt : ∀ m ∈ rest, i < m := (List.pairwise_cons.mp hpair).1
    have hrest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    change phiCl n (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n))
      (Pi.single i 1) * listProdCl n rest) = _
    rw [map_mul, phiCl_single, phiCl_listProd n rest hrest, twBasis_mul]
    have hcoeff : twCoeff (maskSingle i) (fun m => decide (m ∈ rest)) = 1 :=
      twCoeff_single_ordered _ (fun m hm => hgt m (of_decide_eq_true hm))
    rw [hcoeff, one_smul]
    congr 1
    funext m
    simp only [maskXor, maskSingle, List.mem_cons]
    have hi_not : i ∉ rest := fun h => lt_irrefl i (hgt i h)
    by_cases hmi : m = i
    · subst hmi; simp [hi_not]
    · simp [hmi]

private lemma phiCl_surjective (n : ℕ) : Function.Surjective (phiCl n) := by
  intro y
  have hy : y = ∑ s : Mask n, (y.coeff s) • twBasis s := by
    apply TwistedCl.ext; funext r
    rw [tw_sum_coeff, Finset.sum_eq_single r]
    · simp [tw_smul_coeff, twBasis]
    · intro s _ hsr; simp [tw_smul_coeff, twBasis, hsr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgen : ∀ s : Mask n,
      ∃ x : CliffordAlgebra (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)),
        phiCl n x = twBasis s := by
    intro s
    let L : List (Fin n) := (List.finRange n).filter (fun i => s i)
    refine ⟨listProdCl n L, ?_⟩
    rw [phiCl_listProd n L ((List.pairwise_lt_finRange n).filter _)]
    congr 1; funext i
    by_cases hsi : s i = true
    · simp [L, hsi]
    · have hsf : s i = false := Bool.eq_false_iff.mpr hsi
      simp [L, hsf]
  choose xs hxs using hgen
  refine ⟨∑ s : Mask n, (y.coeff s) • xs s, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, hxs]
  exact hy.symm

private lemma clifford_iota_sq (n : ℕ) (i : Fin n) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1) =
      algebraMap (K₀ n) _ (a₀ n i) := by
  rw [CliffordAlgebra.ι_sq_scalar]
  congr 1
  simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma clifford_iota_anticomm (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single j 1) =
    -(CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single j 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1)) := by
  let Q := QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)
  let vi : Fin n → K₀ n := Pi.single i 1
  let vj : Fin n → K₀ n := Pi.single j 1
  let ei := CliffordAlgebra.ι Q vi
  let ej := CliffordAlgebra.ι Q vj
  have hadd : (ei + ej) * (ei + ej) = algebraMap (K₀ n) _ (Q (vi + vj)) := by
    rw [← map_add (CliffordAlgebra.ι Q), CliffordAlgebra.ι_sq_scalar]
  have hQadd : Q (vi + vj) = a₀ n i + a₀ n j := by
    simp only [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    have hsplit : ∀ m : Fin n,
        a₀ n m * ((vi + vj) m * (vi + vj) m) =
        (if m = i then a₀ n i else 0) + (if m = j then a₀ n j else 0) := by
      intro m
      by_cases h1 : m = i
      · subst h1; simp [vi, vj, hij]
      · by_cases h2 : m = j
        · subst h2; simp [vi, vj, h1]
        · simp [vi, vj, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [hQadd, map_add, ← clifford_iota_sq n i, ← clifford_iota_sq n j] at hadd
  change ei * ej = -(ej * ei)
  have hsum0 : ei * ej + ej * ei = 0 := by
    have h1 : ei * ei + (ei * ej + ej * ei) + ej * ej = ei * ei + ej * ej := by
      calc ei * ei + (ei * ej + ej * ei) + ej * ej
          = (ei + ej) * (ei + ej) := by noncomm_ring
        _ = ei * ei + ej * ej := hadd
    have h2 : ei * ei + (ei * ej + ej * ei) + ej * ej = (ei * ei + ej * ej) + (ei * ej + ej * ei) := by
      abel
    rw [h2] at h1
    exact add_left_cancel (h1.trans (add_zero _).symm)
  exact eq_neg_of_add_eq_zero_left hsum0

private lemma mul_listProdCl_sorted (n : ℕ) (i : Fin n) :
    ∀ L : List (Fin n), L.Pairwise (· < ·) →
      ∃ (c : K₀ n) (L' : List (Fin n)),
        L'.Pairwise (· < ·) ∧ (∀ m ∈ L', m = i ∨ m ∈ L) ∧
        CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1) *
          listProdCl n L = c • listProdCl n L'
  | [], _ => by
    refine ⟨1, [i], List.pairwise_singleton _ _, fun m hm => Or.inl (List.mem_singleton.mp hm), ?_⟩
    simp [listProdCl]
  | j :: rest, hpair => by
    have hrest_gt : ∀ m ∈ rest, j < m := (List.pairwise_cons.mp hpair).1
    have hrest_pair : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨1, i :: j :: rest, ?_, fun m hm => by simpa using hm, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hpair⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hmr
        · exact hij
        · exact lt_trans hij (hrest_gt m hmr)
      · simp [listProdCl]
    · refine ⟨a₀ n i, rest, hrest_pair, fun m hm => Or.inr (List.mem_cons_of_mem i hm), ?_⟩
      change CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1) *
        (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1) *
          listProdCl n rest) = _
      rw [← mul_assoc, clifford_iota_sq n i, Algebra.smul_def]
    · obtain ⟨c, L', hL'_pair, hL'_mem, hL'_eq⟩ := mul_listProdCl_sorted n i rest hrest_pair
      refine ⟨-c, j :: L', ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun m hm => ?_, hL'_pair⟩
        rcases hL'_mem m hm with rfl | hmr
        · exact hji
        · exact hrest_gt m hmr
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inr (List.mem_cons_self ..)
        · rcases hL'_mem m hm' with rfl | hmr
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem j hmr)
      · change CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single i 1) *
          (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single j 1) *
            listProdCl n rest) =
          (-c) • (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)) (Pi.single j 1) *
            listProdCl n L')
        rw [← mul_assoc, clifford_iota_anticomm n hji.ne', neg_mul, mul_assoc, hL'_eq,
          Algebra.mul_smul_comm, neg_smul]

private lemma pairwise_lt_eq_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ L₁ L₂ : List α, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: _, [], _, _, h => absurd ((h a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: t₁, b :: t₂, hp₁, hp₂, h => by
    have ht₁ := List.pairwise_cons.mp hp₁
    have ht₂ := List.pairwise_cons.mp hp₂
    have hab : a = b := by
      have ha : a ∈ b :: t₂ := (h a).mp (List.mem_cons_self ..)
      have hb : b ∈ a :: t₁ := (h b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (lt_trans (ht₂.1 a ha') (ht₁.1 b hb')) (lt_irrefl b)
    subst hab
    congr 1
    refine pairwise_lt_eq_of_mem_iff t₁ t₂ ht₁.2 ht₂.2 fun x => ?_
    have ha₁ : a ∉ t₁ := fun hx => lt_irrefl a (ht₁.1 a hx)
    have ha₂ : a ∉ t₂ := fun hx => lt_irrefl a (ht₂.1 a hx)
    by_cases hxa : x = a
    · subst hxa; simp [ha₁, ha₂]
    · simpa [List.mem_cons, hxa] using h x

private lemma listProdCl_eq_filter (n : ℕ) (L : List (Fin n)) (hpair : L.Pairwise (· < ·)) :
    L = (List.finRange n).filter (fun i => decide (i ∈ L)) := by
  refine pairwise_lt_eq_of_mem_iff L ((List.finRange n).filter (fun i => decide (i ∈ L)))
    hpair ((List.pairwise_lt_finRange n).filter _) fun x => ?_
  simp

private lemma clifford_span_top (n : ℕ) :
    let Q := QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)
    Submodule.span (K₀ n)
      (Set.range (fun s : Mask n => listProdCl n ((List.finRange n).filter (fun i => s i)))) = ⊤ := by
  set Q := QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)
  let S : Submodule (K₀ n) (CliffordAlgebra Q) :=
    Submodule.span (K₀ n)
      (Set.range (fun s : Mask n => listProdCl n ((List.finRange n).filter (fun i => s i))))
  have hmem_sorted : ∀ L : List (Fin n), L.Pairwise (· < ·) → listProdCl n L ∈ S := by
    intro L hpair
    rw [listProdCl_eq_filter n L hpair]
    exact Submodule.subset_span ⟨fun i => decide (i ∈ L), rfl⟩
  have h1 : (1 : CliffordAlgebra Q) ∈ S := hmem_sorted [] List.Pairwise.nil
  have hmul : ∀ a : CliffordAlgebra Q, ∀ z ∈ S, a * z ∈ S := by
    intro a
    refine CliffordAlgebra.induction (C := fun a => ∀ z ∈ S, a * z ∈ S) ?_ ?_ ?_ ?_ a
    · intro c z hz
      rw [← Algebra.smul_def]
      exact S.smul_mem c hz
    · intro v z hz
      have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : K₀ n) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hv, map_sum, Finset.sum_mul]
      refine S.sum_mem fun i _ => ?_
      rw [map_smul, Algebra.smul_mul_assoc]
      refine S.smul_mem (v i) ?_
      refine Submodule.span_induction (p := fun w _ => CliffordAlgebra.ι Q (Pi.single i 1) * w ∈ S)
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨s, rfl⟩
        obtain ⟨c, L', hL'_pair, _, hL'_eq⟩ :=
          mul_listProdCl_sorted n i ((List.finRange n).filter (fun j => s j))
            ((List.pairwise_lt_finRange n).filter _)
        rw [hL'_eq]
        exact S.smul_mem c (hmem_sorted L' hL'_pair)
      · rw [mul_zero]; exact S.zero_mem
      · intro x y _ _ hx hy; rw [mul_add]; exact S.add_mem hx hy
      · intro c x _ hx; rw [Algebra.mul_smul_comm]; exact S.smul_mem c hx
    · intro a b ha hb z hz
      rw [mul_assoc]
      exact ha _ (hb z hz)
    · intro a b ha hb z hz
      rw [add_mul]
      exact S.add_mem (ha z hz) (hb z hz)
  rw [eq_top_iff]
  intro x _
  simpa only [mul_one] using hmul x 1 h1

private lemma clifford_noZeroDivisors (n : ℕ) :
    NoZeroDivisors (CliffordAlgebra (QuadraticMap.weightedSumSquares (K₀ n) (a₀ n))) := by
  classical
  set Q := QuadraticMap.weightedSumSquares (K₀ n) (a₀ n)
  let gen : Mask n → CliffordAlgebra Q :=
    fun s => listProdCl n ((List.finRange n).filter (fun i => s i))
  have htop : Submodule.span (K₀ n) (Set.range gen) = ⊤ := clifford_span_top n
  have hfin : Module.Finite (K₀ n) (CliffordAlgebra Q) := by
    rw [Module.finite_def, ← htop]
    exact Submodule.fg_span (Set.finite_range gen)
  have hfin_tw : Module.Finite (K₀ n) (TwistedCl n) := (twEquiv n).symm.finiteDimensional
  have hle : Module.finrank (K₀ n) (CliffordAlgebra Q) ≤ 2 ^ n := by
    have hcoe : ((Finset.univ.image gen : Finset (CliffordAlgebra Q)) : Set (CliffordAlgebra Q)) =
        Set.range gen := by
      simp
    have h1 : Module.finrank (K₀ n) (Submodule.span (K₀ n)
        ((Finset.univ.image gen : Finset (CliffordAlgebra Q)) : Set (CliffordAlgebra Q))) ≤
        (Finset.univ.image gen).card := by
      simpa using finrank_span_le_card (R := K₀ n)
        ((Finset.univ.image gen : Finset (CliffordAlgebra Q)) : Set (CliffordAlgebra Q))
    rw [hcoe, htop, finrank_top] at h1
    calc Module.finrank (K₀ n) (CliffordAlgebra Q)
        ≤ (Finset.univ.image gen).card := h1
      _ ≤ Fintype.card (Mask n) := Finset.card_image_le
      _ = 2 ^ n := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsurj : Function.Surjective (phiCl n).toLinearMap := phiCl_surjective n
  have hge : 2 ^ n ≤ Module.finrank (K₀ n) (CliffordAlgebra Q) := by
    rw [← finrank_twistedCl n]
    exact LinearMap.finrank_le_finrank_of_surjective hsurj
  have heq : Module.finrank (K₀ n) (CliffordAlgebra Q) = Module.finrank (K₀ n) (TwistedCl n) := by
    rw [finrank_twistedCl n]; omega
  have hinj : Function.Injective (phiCl n).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj
  exact Function.Injective.noZeroDivisors (phiCl n) hinj (map_zero _) (map_mul _)

end TwistedClifford

private theorem main_H1 :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1.H1 := by
  intro r m hr _ hlt _
  exact ⟨a₀_anisotropic (m + 2), clifford_noZeroDivisors (m + 2),
    not_pfister_neighbor_K₀ r m hr hlt⟩

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1_H1

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1.H1 :=
  OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R2_H3_R1_H1.main_H1
