import OMAStatements.S_mo_217785

/-!
Proof for MO 217785: complete identification of the degree `(3n - 6)` dual-plane curve
associated to the conormal exact sequence of a smooth complex plane curve `C = V(F)` of
degree `n >= 3`.

Using the affine Cech cover `{D(x_0), D(x_1), D(x_2)}` of `P^2`, Hilbert's Nullstellensatz
produces homogeneous homotopy vectors `a_i` on `D(x_i)` with `a_i . grad F = 1`.
We prove:
1. The connecting homomorphism `delta : H^1(C, O_C(3 - 2n)) -> H^2(P^2, O_{P^2}(3 - 3n))`
   is injective (no mistake in the question).
2. `delta(sigma)` exists (represented by `h_0 = -n * det(a_0, a_1, a_2)`), is unique modulo
   Cech 2-coboundaries, and is nonzero; hence the dual curve polynomial `Phi` of degree
   `3n - 6` is independent of the representative and nonzero.
3. By the Koszul complex on `grad F` and apolarity, `Phi` is the unique (up to nonzero
   scalar) homogeneous polynomial of degree `3n - 6` annihilated by the Jacobian ideal
   differential operators `J(F)(d/du_0, d/du_1, d/du_2)` (the Macaulay inverse system
   generator in the socle degree `3n - 6` of the Artinian Gorenstein ring `C[x_0,x_1,x_2]/J(F)`).
4. Via Serre duality, `serrePairing h g = 0 <-> g in J(F)` for homogeneous `g` of degree
   `3n - 6`, so geometrically `Phi(u) = 0 <-> (u_0 X_0 + u_1 X_1 + u_2 X_2)^(3n - 6) in J(F)`.
-/

namespace MO217785Proof

open OMA.S_mo_217785

/-! ### Part 1: Basic Laurent3, weight, and polyToLaurent API -/

private lemma weight_one_eq (d : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) d = d 0 + d 1 + d 2 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]

private lemma degree_eq_sum (d : Fin 3 →₀ ℕ) :
    d.degree = d 0 + d 1 + d 2 := by
  change ∑ i ∈ d.support, d i = d 0 + d 1 + d 2
  rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
    Fin.sum_univ_three]

private lemma isHomog_poly_coeff_sum {P : Poly3} {n : ℕ} {d : Fin 3 →₀ ℕ}
    (hP : P.IsHomogeneous n) (hd : MvPolynomial.coeff d P ≠ 0) :
    d 0 + d 1 + d 2 = n := by
  rw [← weight_one_eq]
  exact hP hd

private lemma isHomogeneous_monomial_sum (d : Fin 3 →₀ ℕ) (c : ℂ) {n : ℕ}
    (hd : d 0 + d 1 + d 2 = n) :
    (MvPolynomial.monomial d c).IsHomogeneous n :=
  MvPolynomial.isHomogeneous_monomial c (by rw [degree_eq_sum]; exact hd)

private lemma laurent_ext {α β : Laurent3} (h : ∀ e, α.coeff e = β.coeff e) : α = β := by
  cases α with | ofCoeff f =>
  cases β with | ofCoeff g =>
  congr 1
  ext e
  exact h e

private lemma single_pow (e : Fin 3 → ℤ) (k : ℕ) :
    (AddMonoidAlgebra.single e (1 : ℂ)) ^ k = AddMonoidAlgebra.single (k • e) (1 : ℂ) := by
  induction k with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]

private noncomputable def expToZ (d : Fin 3 →₀ ℕ) : Fin 3 → ℤ := fun i => (d i : ℤ)

private lemma polyToLaurent_monomial (d : Fin 3 →₀ ℕ) (c : ℂ) :
    polyToLaurent (MvPolynomial.monomial d c) = AddMonoidAlgebra.single (expToZ d) c := by
  have h1 : MvPolynomial.monomial d c =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
        MvPolynomial.X 2 ^ d 2) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  rw [h1, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  unfold polyToLaurent
  rw [MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rw [single_pow, single_pow, single_pow, Algebra.algebraMap_eq_smul_one,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single]
  simp only [mul_one, zero_add]
  congr 1
  ext i
  fin_cases i <;> simp [expToZ]

private lemma expToZ_injective : Function.Injective expToZ := by
  intro d₁ d₂ h
  ext i
  exact Int.ofNat.inj (congr_fun h i)

private lemma polyToLaurent_coeff (P : Poly3) (e : Fin 3 → ℤ) :
    (polyToLaurent P).coeff e =
      if ∀ i, 0 ≤ e i then
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun i => (e i).toNat) P
      else 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · subst h1
      have hsym : (Finsupp.equivFunOnFinite.symm fun i => (expToZ d i).toNat) = d := by
        ext i; simp [expToZ]
      rw [hsym, MvPolynomial.coeff_monomial, if_pos rfl]
    · exfalso; apply h2; subst h1; intro i; exact Int.natCast_nonneg (d i)
    · rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply h1
      ext i
      have hi : d i = (e i).toNat := by
        simpa using DFunLike.congr_fun heq i
      change (d i : ℤ) = e i
      rw [hi, Int.toNat_of_nonneg (h2 i)]
    · rfl
  | add p q ihp ihq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq]
    split_ifs <;> simp

private lemma polyToLaurent_nonneg (P : Poly3) (e : Fin 3 → ℤ)
    (he : (polyToLaurent P).coeff e ≠ 0) : ∀ k : Fin 3, 0 ≤ e k := by
  rw [polyToLaurent_coeff] at he
  by_contra h
  exact he (if_neg h)

private lemma polyToLaurent_onOpen1 (P : Poly3) (i : Fin 3) : OnOpen1 i (polyToLaurent P) :=
  fun e he k _ => polyToLaurent_nonneg P e he k

private lemma polyToLaurent_onOpen2 (P : Poly3) (i j : Fin 3) : OnOpen2 i j (polyToLaurent P) :=
  fun e he k _ _ => polyToLaurent_nonneg P e he k

private lemma polyToLaurent_isHomog {P : Poly3} {d : ℕ} (hP : P.IsHomogeneous d) :
    IsHomog (d : ℤ) (polyToLaurent P) := by
  intro e he
  have hnn := polyToLaurent_nonneg P e he
  rw [polyToLaurent_coeff, if_pos hnn] at he
  have hdeg := isHomog_poly_coeff_sum hP he
  simp only [Finsupp.coe_equivFunOnFinite_symm] at hdeg
  have h0 : ((e 0).toNat : ℤ) = e 0 := Int.toNat_of_nonneg (hnn 0)
  have h1 : ((e 1).toNat : ℤ) = e 1 := Int.toNat_of_nonneg (hnn 1)
  have h2 : ((e 2).toNat : ℤ) = e 2 := Int.toNat_of_nonneg (hnn 2)
  have hcast : ((e 0).toNat : ℤ) + ((e 1).toNat : ℤ) + ((e 2).toNat : ℤ) = (d : ℤ) := by
    exact_mod_cast hdeg
  linarith

private lemma isHomog_zero (d : ℤ) : IsHomog d 0 := fun _ h => (h rfl).elim
private lemma onOpen1_zero (i : Fin 3) : OnOpen1 i 0 := fun _ h => (h rfl).elim
private lemma onOpen2_zero (i j : Fin 3) : OnOpen2 i j 0 := fun _ h => (h rfl).elim

private lemma isHomog_add {d : ℤ} {α β : Laurent3} (hα : IsHomog d α) (hβ : IsHomog d β) :
    IsHomog d (α + β) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  by_cases h1 : α.coeff e = 0
  · rw [h1, zero_add] at he; exact hβ e he
  · exact hα e h1

private lemma isHomog_neg {d : ℤ} {α : Laurent3} (hα : IsHomog d α) : IsHomog d (-α) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at he
  exact hα e he

private lemma isHomog_sub {d : ℤ} {α β : Laurent3} (hα : IsHomog d α) (hβ : IsHomog d β) :
    IsHomog d (α - β) := by
  rw [sub_eq_add_neg]; exact isHomog_add hα (isHomog_neg hβ)

private lemma isHomog_smul {d : ℤ} {α : Laurent3} (c : ℂ) (hα : IsHomog d α) :
    IsHomog d (c • α) := by
  intro e he
  have h1 : α.coeff e ≠ 0 := by intro h0; apply he; simp [h0]
  exact hα e h1

private lemma isHomog_mul {d₁ d₂ : ℤ} {α β : Laurent3}
    (hα : IsHomog d₁ α) (hβ : IsHomog d₂ β) : IsHomog (d₁ + d₂) (α * β) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at he
  by_contra hne
  apply he
  refine Finset.sum_eq_zero fun e₁ he₁ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun e₂ he₂ => ?_
  rw [if_neg]
  intro hsum
  apply hne
  have h1 := hα e₁ (Finsupp.mem_support_iff.mp he₁)
  have h2 := hβ e₂ (Finsupp.mem_support_iff.mp he₂)
  rw [← hsum]
  simp only [Pi.add_apply]
  linarith

private lemma onOpen1_add {i : Fin 3} {α β : Laurent3} (hα : OnOpen1 i α) (hβ : OnOpen1 i β) :
    OnOpen1 i (α + β) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  by_cases h1 : α.coeff e = 0
  · rw [h1, zero_add] at he; exact hβ e he
  · exact hα e h1

private lemma onOpen1_neg {i : Fin 3} {α : Laurent3} (hα : OnOpen1 i α) : OnOpen1 i (-α) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at he
  exact hα e he

private lemma onOpen1_sub {i : Fin 3} {α β : Laurent3} (hα : OnOpen1 i α) (hβ : OnOpen1 i β) :
    OnOpen1 i (α - β) := by
  rw [sub_eq_add_neg]; exact onOpen1_add hα (onOpen1_neg hβ)

private lemma onOpen1_smul {i : Fin 3} {α : Laurent3} (c : ℂ) (hα : OnOpen1 i α) :
    OnOpen1 i (c • α) := by
  intro e he
  have h1 : α.coeff e ≠ 0 := by intro h0; apply he; simp [h0]
  exact hα e h1

private lemma onOpen1_mul {i : Fin 3} {α β : Laurent3} (hα : OnOpen1 i α) (hβ : OnOpen1 i β) :
    OnOpen1 i (α * β) := by
  intro e he k hk
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at he
  by_contra hneg
  apply he
  refine Finset.sum_eq_zero fun e₁ he₁ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun e₂ he₂ => ?_
  rw [if_neg]
  intro hsum
  apply hneg
  have h1 := hα e₁ (Finsupp.mem_support_iff.mp he₁) k hk
  have h2 := hβ e₂ (Finsupp.mem_support_iff.mp he₂) k hk
  rw [← hsum]
  exact add_nonneg h1 h2

private lemma onOpen2_add {i j : Fin 3} {α β : Laurent3}
    (hα : OnOpen2 i j α) (hβ : OnOpen2 i j β) : OnOpen2 i j (α + β) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  by_cases h1 : α.coeff e = 0
  · rw [h1, zero_add] at he; exact hβ e he
  · exact hα e h1

private lemma onOpen2_neg {i j : Fin 3} {α : Laurent3} (hα : OnOpen2 i j α) :
    OnOpen2 i j (-α) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at he
  exact hα e he

private lemma onOpen2_sub {i j : Fin 3} {α β : Laurent3}
    (hα : OnOpen2 i j α) (hβ : OnOpen2 i j β) : OnOpen2 i j (α - β) := by
  rw [sub_eq_add_neg]; exact onOpen2_add hα (onOpen2_neg hβ)

private lemma onOpen2_smul {i j : Fin 3} {α : Laurent3} (c : ℂ) (hα : OnOpen2 i j α) :
    OnOpen2 i j (c • α) := by
  intro e he
  have h1 : α.coeff e ≠ 0 := by intro h0; apply he; simp [h0]
  exact hα e h1

private lemma onOpen2_mul {i j : Fin 3} {α β : Laurent3}
    (hα : OnOpen2 i j α) (hβ : OnOpen2 i j β) : OnOpen2 i j (α * β) := by
  intro e he k hki hkj
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at he
  by_contra hneg
  apply he
  refine Finset.sum_eq_zero fun e₁ he₁ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun e₂ he₂ => ?_
  rw [if_neg]
  intro hsum
  apply hneg
  have h1 := hα e₁ (Finsupp.mem_support_iff.mp he₁) k hki hkj
  have h2 := hβ e₂ (Finsupp.mem_support_iff.mp he₂) k hki hkj
  rw [← hsum]
  exact add_nonneg h1 h2

private lemma onOpen1_to_onOpen2_left {i j : Fin 3} {α : Laurent3} (h : OnOpen1 i α) :
    OnOpen2 i j α := fun e he k hki _ => h e he k hki

private lemma onOpen1_to_onOpen2_right {i j : Fin 3} {α : Laurent3} (h : OnOpen1 j α) :
    OnOpen2 i j α := fun e he k _ hkj => h e he k hkj

private noncomputable def invX (i : Fin 3) (N : ℕ) : Laurent3 :=
  AddMonoidAlgebra.single (Pi.single i (-(N : ℤ))) (1 : ℂ)

private lemma isHomog_invX (i : Fin 3) (N : ℕ) : IsHomog (-(N : ℤ)) (invX i N) := by
  intro e he
  unfold invX at he
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at he
  have hEq : Pi.single i (-(N : ℤ)) = e := by
    by_contra hne; exact he (if_neg hne)
  subst hEq
  fin_cases i <;> simp

private lemma onOpen1_invX (i : Fin 3) (N : ℕ) : OnOpen1 i (invX i N) := by
  intro e he k hk
  unfold invX at he
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at he
  have hEq : Pi.single i (-(N : ℤ)) = e := by
    by_contra hne; exact he (if_neg hne)
  subst hEq
  simp [hk]

private lemma polyToLaurent_X_pow_mul_invX (i : Fin 3) (N : ℕ) :
    polyToLaurent (MvPolynomial.X i ^ N) * invX i N = 1 := by
  unfold polyToLaurent invX
  rw [map_pow, MvPolynomial.aeval_X, single_pow, AddMonoidAlgebra.single_mul_single, mul_one,
    AddMonoidAlgebra.one_def]
  congr 1
  ext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

private lemma pderiv_isHomogeneous {F : Poly3} {n : ℕ}
    (hF : F.IsHomogeneous n) (i : Fin 3) :
    (MvPolynomial.pderiv i F).IsHomogeneous (n - 1) := by
  rw [F.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [MvPolynomial.pderiv_monomial]
  have hd_deg : d 0 + d 1 + d 2 = n := isHomog_poly_coeff_sum hF (Finsupp.mem_support_iff.mp hd)
  by_cases hdi : d i = 0
  · simp [hdi, MvPolynomial.isHomogeneous_zero]
  · refine isHomogeneous_monomial_sum _ _ ?_
    have hpos : 1 ≤ d i := Nat.pos_of_ne_zero hdi
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    fin_cases i <;> simp at hpos ⊢ <;> omega

private lemma euler_identity_poly {F : Poly3} {n : ℕ} (hF : F.IsHomogeneous n) :
    ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i F = (n : ℂ) • F := by
  rw [F.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_deg : d 0 + d 1 + d 2 = n := isHomog_poly_coeff_sum hF (Finsupp.mem_support_iff.mp hd)
  simp_rw [MvPolynomial.X_mul_pderiv_monomial]
  rw [Fin.sum_univ_three, ← add_nsmul, ← add_nsmul, hd_deg, ← Nat.cast_smul_eq_nsmul ℂ]

private lemma euler_identity_laurent {F : Poly3} {n : ℕ} (hF : F.IsHomogeneous n) :
    dot3 coordVec (gradVec F) = (n : ℂ) • polyToLaurent F := by
  have h := congr_arg polyToLaurent (euler_identity_poly hF)
  rw [map_sum, Fin.sum_univ_three, map_mul, map_mul, map_mul, map_smul] at h
  exact h

private lemma laurent_mul_eq_zero_iff (α β : Laurent3) :
    α * β = 0 ↔ α = 0 ∨ β = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    rcases hne with ⟨hα, hβ⟩
    have hα_ne : α.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hz; apply hα; exact laurent_ext fun e => by simp [hz]
    have hβ_ne : β.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hz; apply hβ; exact laurent_ext fun e => by simp [hz]
    let toL : (Fin 3 → ℤ) ≃ Lex (Fin 3 → ℤ) := toLex
    have hαL : (α.coeff.support.image toL).Nonempty := hα_ne.image _
    have hβL : (β.coeff.support.image toL).Nonempty := hβ_ne.image _
    set m1L := (α.coeff.support.image toL).max' hαL
    set m2L := (β.coeff.support.image toL).max' hβL
    set m1 := ofLex m1L
    set m2 := ofLex m2L
    have hm1_mem : m1 ∈ α.coeff.support := by
      have := Finset.max'_mem (α.coeff.support.image toL) hαL
      rcases Finset.mem_image.mp this with ⟨x, hx, hxe⟩
      have : x = m1 := by simpa [m1, toL] using congr_arg ofLex hxe
      rwa [← this]
    have hm2_mem : m2 ∈ β.coeff.support := by
      have := Finset.max'_mem (β.coeff.support.image toL) hβL
      rcases Finset.mem_image.mp this with ⟨x, hx, hxe⟩
      have : x = m2 := by simpa [m2, toL] using congr_arg ofLex hxe
      rwa [← this]
    have hm1_max : ∀ x ∈ α.coeff.support, toLex x ≤ m1L :=
      fun x hx => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
    have hm2_max : ∀ y ∈ β.coeff.support, toLex y ≤ m2L :=
      fun y hy => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hy)
    have hcoeff : (α * β).coeff (m1 + m2) = α.coeff m1 * β.coeff m2 := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single m1]
      · rw [Finsupp.sum, Finset.sum_eq_single m2]
        · simp
        · intro y _ hyne
          rw [if_neg]
          intro hsum
          exact hyne (add_left_cancel hsum)
        · intro h0; exact (h0 hm2_mem).elim
      · intro x hx hxne
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [if_neg]
        intro hsum
        have hxlt : toLex x < m1L := lt_of_le_of_ne (hm1_max x hx) (fun he => hxne (by
          have := congr_arg ofLex he; simpa [m1] using this))
        have hyle : toLex y ≤ m2L := hm2_max y hy
        have hlt : toLex x + toLex y < m1L + m2L := add_lt_add_of_lt_of_le hxlt hyle
        have heq : toLex x + toLex y = m1L + m2L := by
          change toLex (x + y) = toLex (m1 + m2)
          rw [hsum]
        exact hlt.ne heq
      · intro h0; exact (h0 hm1_mem).elim
    have h0 : (α * β).coeff (m1 + m2) = 0 := by rw [h]; rfl
    rw [hcoeff] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Finsupp.mem_support_iff.mp hm1_mem h1
    · exact Finsupp.mem_support_iff.mp hm2_mem h2
  · rintro (rfl | rfl) <;> simp

/-! ### Part 2: Čech cohomology of O_{ℙ²}(d) on the standard affine cover -/

private lemma cech0_of_neg_deg {d : ℤ} (hd : d < 0) {f : Fin 3 → Laurent3}
    (hf : ∀ i, IsHomog d (f i) ∧ OnOpen1 i (f i))
    (h01 : f 1 - f 0 = 0) (h02 : f 2 - f 0 = 0) : ∀ i, f i = 0 := by
  have heq1 : f 1 = f 0 := sub_eq_zero.mp h01
  have heq2 : f 2 = f 0 := sub_eq_zero.mp h02
  have hf0 : f 0 = 0 := by
    refine laurent_ext fun e => ?_
    by_contra hne
    have hdeg := (hf 0).1 e hne
    have he1 : 0 ≤ e 1 := (hf 0).2 e hne 1 (by decide)
    have he2 : 0 ≤ e 2 := (hf 0).2 e hne 2 (by decide)
    have he0 : 0 ≤ e 0 := (hf 1).2 e (by rwa [heq1]) 0 (by decide)
    linarith
  intro i
  fin_cases i
  · exact hf0
  · change f 1 = 0; rw [heq1, hf0]
  · change f 2 = 0; rw [heq2, hf0]

private lemma cech0_deg_zero {f : Fin 3 → Laurent3}
    (hf : ∀ i, IsHomog 0 (f i) ∧ OnOpen1 i (f i))
    (h01 : f 1 - f 0 = 0) (h02 : f 2 - f 0 = 0) :
    ∃ lam : ℂ, ∀ i, f i = lam • (1 : Laurent3) := by
  have heq1 : f 1 = f 0 := sub_eq_zero.mp h01
  have heq2 : f 2 = f 0 := sub_eq_zero.mp h02
  refine ⟨(f 0).coeff 0, fun i => ?_⟩
  have hf0 : f 0 = (f 0).coeff 0 • (1 : Laurent3) := by
    refine laurent_ext fun e => ?_
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg (Ne.symm he)]
      by_contra hne
      have hdeg := (hf 0).1 e hne
      have he1 : 0 ≤ e 1 := (hf 0).2 e hne 1 (by decide)
      have he2 : 0 ≤ e 2 := (hf 0).2 e hne 2 (by decide)
      have he0 : 0 ≤ e 0 := (hf 1).2 e (by rwa [heq1]) 0 (by decide)
      apply he
      ext k
      fin_cases k <;> simp <;> linarith
  fin_cases i
  · exact hf0
  · change f 1 = (f 0).coeff 0 • 1; rw [heq1]; exact hf0
  · change f 2 = (f 0).coeff 0 • 1; rw [heq2]; exact hf0

private lemma cech1_vanish {d : ℤ} {g12 g02 g01 : Laurent3}
    (h12 : IsHomog d g12 ∧ OnOpen2 1 2 g12)
    (h02 : IsHomog d g02 ∧ OnOpen2 0 2 g02)
    (h01 : IsHomog d g01 ∧ OnOpen2 0 1 g01)
    (hcoc : g12 - g02 + g01 = 0) :
    ∃ f : Fin 3 → Laurent3,
      (∀ i, IsHomog d (f i) ∧ OnOpen1 i (f i)) ∧
      f 2 - f 1 = g12 ∧ f 2 - f 0 = g02 ∧ f 1 - f 0 = g01 := by
  let f0 : Laurent3 := -(AddMonoidAlgebra.ofCoeff (g01.coeff.filter fun e => e 0 < 0))
  let f1 : Laurent3 := AddMonoidAlgebra.ofCoeff (g01.coeff.filter fun e => 0 ≤ e 0)
  let f2 : Laurent3 := AddMonoidAlgebra.ofCoeff (g02.coeff.filter fun e => 0 ≤ e 0)
  have hcoc_e : ∀ e, g12.coeff e - g02.coeff e + g01.coeff e = 0 := fun e => by
    have := congr_arg (fun α : Laurent3 => α.coeff e) hcoc
    simpa [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub] using this
  have hg12_neg0 : ∀ e, e 0 < 0 → g12.coeff e = 0 := fun e he0 => by
    by_contra hne; linarith [h12.2 e hne 0 (by decide) (by decide)]
  have hg02_neg1 : ∀ e, e 1 < 0 → g02.coeff e = 0 := fun e he1 => by
    by_contra hne; linarith [h02.2 e hne 1 (by decide) (by decide)]
  have hf0_c : ∀ e, f0.coeff e = if e 0 < 0 then -g01.coeff e else 0 := fun e => by
    dsimp [f0]
    rw [Finsupp.filter_apply]
    split_ifs <;> ring
  have hf1_c : ∀ e, f1.coeff e = if 0 ≤ e 0 then g01.coeff e else 0 := fun e => by
    dsimp [f1]
    rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  have hf2_c : ∀ e, f2.coeff e = if 0 ≤ e 0 then g02.coeff e else 0 := fun e => by
    dsimp [f2]
    rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  refine ⟨![f0, f1, f2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change IsHomog d f0 ∧ OnOpen1 0 f0
      refine ⟨fun e he => ?_, fun e he k hk => ?_⟩
      · rw [hf0_c] at he
        split_ifs at he with hp
        · exact h01.1 e (neg_ne_zero.mp he)
        · exact (he rfl).elim
      · rw [hf0_c] at he
        split_ifs at he with hp
        · have he' := neg_ne_zero.mp he
          fin_cases k
          · exact (hk rfl).elim
          · by_contra hlt
            push Not at hlt
            have h1 := hg12_neg0 e hp
            have h2 := hg02_neg1 e hlt
            have h3 := hcoc_e e
            rw [h1, h2] at h3
            exact he' (by linear_combination h3)
          · exact h01.2 e he' 2 (by decide) (by decide)
        · exact (he rfl).elim
    · change IsHomog d f1 ∧ OnOpen1 1 f1
      refine ⟨fun e he => ?_, fun e he k hk => ?_⟩
      · rw [hf1_c] at he
        split_ifs at he with hp
        · exact h01.1 e he
        · exact (he rfl).elim
      · rw [hf1_c] at he
        split_ifs at he with hp
        · fin_cases k
          · exact hp
          · exact (hk rfl).elim
          · exact h01.2 e he 2 (by decide) (by decide)
        · exact (he rfl).elim
    · change IsHomog d f2 ∧ OnOpen1 2 f2
      refine ⟨fun e he => ?_, fun e he k hk => ?_⟩
      · rw [hf2_c] at he
        split_ifs at he with hp
        · exact h02.1 e he
        · exact (he rfl).elim
      · rw [hf2_c] at he
        split_ifs at he with hp
        · fin_cases k
          · exact hp
          · exact h02.2 e he 1 (by decide) (by decide)
          · exact (hk rfl).elim
        · exact (he rfl).elim
  · change f2 - f1 = g12
    refine laurent_ext fun e => ?_
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf2_c, hf1_c]
    by_cases hp : 0 ≤ e 0
    · rw [if_pos hp, if_pos hp]
      linear_combination -(hcoc_e e)
    · rw [if_neg hp, if_neg hp, sub_self, hg12_neg0 e (by omega)]
  · change f2 - f0 = g02
    refine laurent_ext fun e => ?_
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf2_c, hf0_c]
    by_cases hp : 0 ≤ e 0
    · rw [if_pos hp, if_neg (by omega)]; ring
    · rw [if_neg hp, if_pos (by omega)]
      have h1 := hg12_neg0 e (by omega)
      have h3 := hcoc_e e
      rw [h1] at h3
      linear_combination h3
  · change f1 - f0 = g01
    refine laurent_ext fun e => ?_
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf1_c, hf0_c]
    by_cases hp : 0 ≤ e 0
    · rw [if_pos hp, if_neg (by omega)]; ring
    · rw [if_neg hp, if_pos (by omega)]; ring

private lemma isCech2Coboundary_iff {d : ℤ} {h : Laurent3} (hh : IsHomog d h) :
    IsCech2Coboundary d h ↔ ∀ e : Fin 3 → ℤ, (∀ k : Fin 3, e k < 0) → h.coeff e = 0 := by
  constructor
  · rintro ⟨g12, g02, g01, _, ho12, _, ho02, _, ho01, rfl⟩ e he
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply]
    have h1 : g12.coeff e = 0 := by
      by_contra hne; linarith [ho12 e hne 0 (by decide) (by decide), he 0]
    have h2 : g02.coeff e = 0 := by
      by_contra hne; linarith [ho02 e hne 1 (by decide) (by decide), he 1]
    have h3 : g01.coeff e = 0 := by
      by_contra hne; linarith [ho01 e hne 2 (by decide) (by decide), he 2]
    rw [h1, h2, h3]; ring
  · intro hall
    let g12 : Laurent3 := AddMonoidAlgebra.ofCoeff (h.coeff.filter fun e => 0 ≤ e 0)
    let g02 : Laurent3 := -(AddMonoidAlgebra.ofCoeff (h.coeff.filter fun e => e 0 < 0 ∧ 0 ≤ e 1))
    let g01 : Laurent3 := AddMonoidAlgebra.ofCoeff (h.coeff.filter fun e => e 0 < 0 ∧ e 1 < 0)
    refine ⟨g12, g02, g01, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [g12, Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact hh e he
      · exact (he rfl).elim
    · intro e he k hk1 hk2
      have hk0 : k = 0 := by fin_cases k <;> simp_all
      subst hk0
      simp only [g12, Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact hp
      · exact (he rfl).elim
    · intro e he
      simp only [g02, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero,
        Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact hh e he
      · exact (he rfl).elim
    · intro e he k hk0 hk2
      have hk1 : k = 1 := by fin_cases k <;> simp_all
      subst hk1
      simp only [g02, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero,
        Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact hp.2
      · exact (he rfl).elim
    · intro e he
      simp only [g01, Finsupp.filter_apply] at he
      split_ifs at he with hp
      · exact hh e he
      · exact (he rfl).elim
    · intro e he k hk0 hk1
      have hk2 : k = 2 := by fin_cases k <;> simp_all
      subst hk2
      simp only [g01, Finsupp.filter_apply] at he
      split_ifs at he with hp
      · by_contra hlt
        push Not at hlt
        apply he
        refine hall e fun m => ?_
        fin_cases m
        · exact hp.1
        · exact hp.2
        · exact hlt
      · exact (he rfl).elim
    · refine laurent_ext fun e => ?_
      simp only [g12, g02, g01, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_neg, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply,
        Finsupp.filter_apply]
      by_cases h0 : 0 ≤ e 0
      · rw [if_pos h0, if_neg (by omega), if_neg (by omega)]; ring
      · by_cases h1 : 0 ≤ e 1
        · rw [if_neg h0, if_pos ⟨by omega, h1⟩, if_neg (by omega)]; ring
        · rw [if_neg h0, if_neg (by omega), if_pos ⟨by omega, by omega⟩]; ring

private lemma isCech2Coboundary_add {d : ℤ} {h₁ h₂ : Laurent3}
    (h1 : IsCech2Coboundary d h₁) (h2 : IsCech2Coboundary d h₂) :
    IsCech2Coboundary d (h₁ + h₂) := by
  rcases h1 with ⟨a12, a02, a01, ha12, oa12, ha02, oa02, ha01, oa01, rfl⟩
  rcases h2 with ⟨b12, b02, b01, hb12, ob12, hb02, ob02, hb01, ob01, rfl⟩
  refine ⟨a12 + b12, a02 + b02, a01 + b01,
    isHomog_add ha12 hb12, onOpen2_add oa12 ob12,
    isHomog_add ha02 hb02, onOpen2_add oa02 ob02,
    isHomog_add ha01 hb01, onOpen2_add oa01 ob01, by ring⟩

private lemma isCech2Coboundary_neg {d : ℤ} {h : Laurent3}
    (hh : IsCech2Coboundary d h) : IsCech2Coboundary d (-h) := by
  rcases hh with ⟨a12, a02, a01, ha12, oa12, ha02, oa02, ha01, oa01, rfl⟩
  refine ⟨-a12, -a02, -a01, isHomog_neg ha12, onOpen2_neg oa12,
    isHomog_neg ha02, onOpen2_neg oa02, isHomog_neg ha01, onOpen2_neg oa01, by ring⟩

private lemma isCech2Coboundary_sub {d : ℤ} {h₁ h₂ : Laurent3}
    (h1 : IsCech2Coboundary d h₁) (h2 : IsCech2Coboundary d h₂) :
    IsCech2Coboundary d (h₁ - h₂) := by
  rw [sub_eq_add_neg]; exact isCech2Coboundary_add h1 (isCech2Coboundary_neg h2)

private lemma isCech2Coboundary_smul {d : ℤ} {h : Laurent3} (c : ℂ)
    (hh : IsCech2Coboundary d h) : IsCech2Coboundary d (c • h) := by
  rcases hh with ⟨a12, a02, a01, ha12, oa12, ha02, oa02, ha01, oa01, rfl⟩
  refine ⟨c • a12, c • a02, c • a01, isHomog_smul c ha12, onOpen2_smul c oa12,
    isHomog_smul c ha02, onOpen2_smul c oa02, isHomog_smul c ha01, onOpen2_smul c oa01, ?_⟩
  rw [smul_add, smul_sub]

private lemma isCech2Coboundary_mul_poly {d : ℤ} {m : ℕ} {P : Poly3} {h : Laurent3}
    (hP : P.IsHomogeneous m) (hh : IsCech2Coboundary d h) :
    IsCech2Coboundary ((m : ℤ) + d) (polyToLaurent P * h) := by
  rcases hh with ⟨a12, a02, a01, ha12, oa12, ha02, oa02, ha01, oa01, rfl⟩
  have hPh := polyToLaurent_isHomog hP
  refine ⟨polyToLaurent P * a12, polyToLaurent P * a02, polyToLaurent P * a01,
    isHomog_mul hPh ha12, onOpen2_mul (polyToLaurent_onOpen2 P 1 2) oa12,
    isHomog_mul hPh ha02, onOpen2_mul (polyToLaurent_onOpen2 P 0 2) oa02,
    isHomog_mul hPh ha01, onOpen2_mul (polyToLaurent_onOpen2 P 0 1) oa01, by ring⟩

private lemma connecting_injective {n : ℕ} {F : Poly3} (hF : IsSmoothPlaneCurve n F)
    (σ12 σ02 σ01 h : Laurent3)
    (hσ12 : IsHomog (3 - 2 * (n : ℤ)) σ12) (oσ12 : OnOpen2 1 2 σ12)
    (hσ02 : IsHomog (3 - 2 * (n : ℤ)) σ02) (oσ02 : OnOpen2 0 2 σ02)
    (hσ01 : IsHomog (3 - 2 * (n : ℤ)) σ01) (oσ01 : OnOpen2 0 1 σ01)
    (_hh : IsHomog (3 - 3 * (n : ℤ)) h)
    (hdelta : polyToLaurent F * h = σ12 - σ02 + σ01)
    (hcob : IsCech2Coboundary (3 - 3 * (n : ℤ)) h) :
    ∃ (f : Fin 3 → Laurent3) (q12 q02 q01 : Laurent3),
      (∀ i, IsHomog (3 - 2 * (n : ℤ)) (f i) ∧ OnOpen1 i (f i)) ∧
      IsHomog (3 - 3 * (n : ℤ)) q12 ∧ OnOpen2 1 2 q12 ∧
      IsHomog (3 - 3 * (n : ℤ)) q02 ∧ OnOpen2 0 2 q02 ∧
      IsHomog (3 - 3 * (n : ℤ)) q01 ∧ OnOpen2 0 1 q01 ∧
      σ12 - (f 2 - f 1) = polyToLaurent F * q12 ∧
      σ02 - (f 2 - f 0) = polyToLaurent F * q02 ∧
      σ01 - (f 1 - f 0) = polyToLaurent F * q01 := by
  rcases hcob with ⟨q12, q02, q01, hq12, oq12, hq02, oq02, hq01, oq01, rfl⟩
  have hFh : IsHomog (n : ℤ) (polyToLaurent F) := polyToLaurent_isHomog hF.2.1
  have hdeg_eq : (n : ℤ) + (3 - 3 * (n : ℤ)) = 3 - 2 * (n : ℤ) := by ring
  have hg12 : IsHomog (3 - 2 * (n : ℤ)) (σ12 - polyToLaurent F * q12) ∧
      OnOpen2 1 2 (σ12 - polyToLaurent F * q12) :=
    ⟨isHomog_sub hσ12 (hdeg_eq ▸ isHomog_mul hFh hq12),
      onOpen2_sub oσ12 (onOpen2_mul (polyToLaurent_onOpen2 F 1 2) oq12)⟩
  have hg02 : IsHomog (3 - 2 * (n : ℤ)) (σ02 - polyToLaurent F * q02) ∧
      OnOpen2 0 2 (σ02 - polyToLaurent F * q02) :=
    ⟨isHomog_sub hσ02 (hdeg_eq ▸ isHomog_mul hFh hq02),
      onOpen2_sub oσ02 (onOpen2_mul (polyToLaurent_onOpen2 F 0 2) oq02)⟩
  have hg01 : IsHomog (3 - 2 * (n : ℤ)) (σ01 - polyToLaurent F * q01) ∧
      OnOpen2 0 1 (σ01 - polyToLaurent F * q01) :=
    ⟨isHomog_sub hσ01 (hdeg_eq ▸ isHomog_mul hFh hq01),
      onOpen2_sub oσ01 (onOpen2_mul (polyToLaurent_onOpen2 F 0 1) oq01)⟩
  have hcoc : (σ12 - polyToLaurent F * q12) - (σ02 - polyToLaurent F * q02) +
      (σ01 - polyToLaurent F * q01) = 0 := by
    linear_combination -hdelta
  obtain ⟨f, hf, hf12, hf02, hf01⟩ := cech1_vanish hg12 hg02 hg01 hcoc
  refine ⟨f, q12, q02, q01, hf, hq12, oq12, hq02, oq02, hq01, oq01, ?_, ?_, ?_⟩
  · linear_combination -hf12
  · linear_combination -hf02
  · linear_combination -hf01

/-! ### Part 3: Nullstellensatz matrix and contracting homotopy vectors -/

private lemma homogeneousComponent_mul_homogeneous {P Q : Poly3} {d k : ℕ}
    (hQ : Q.IsHomogeneous d) (hd : d ≤ k) :
    MvPolynomial.homogeneousComponent k (P * Q) =
      MvPolynomial.homogeneousComponent (k - d) P * Q := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, degree_eq_sum]
  by_cases he : e 0 + e 1 + e 2 = k
  · rw [if_pos he, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    have hxy_sum : xy.1 + xy.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    rw [MvPolynomial.coeff_homogeneousComponent, degree_eq_sum]
    by_cases hQ0 : MvPolynomial.coeff xy.2 Q = 0
    · simp [hQ0]
    · have h2 : xy.2 0 + xy.2 1 + xy.2 2 = d := isHomog_poly_coeff_sum hQ hQ0
      have h1 : xy.1 0 + xy.1 1 + xy.1 2 = k - d := by
        have h0 : xy.1 0 + xy.2 0 = e 0 := DFunLike.congr_fun hxy_sum 0
        have h1' : xy.1 1 + xy.2 1 = e 1 := DFunLike.congr_fun hxy_sum 1
        have h2' : xy.1 2 + xy.2 2 = e 2 := DFunLike.congr_fun hxy_sum 2
        omega
      rw [if_pos h1]
  · rw [if_neg he]
    have hmul : (MvPolynomial.homogeneousComponent (k - d) P * Q).IsHomogeneous k := by
      have := (MvPolynomial.homogeneousComponent_isHomogeneous (k - d) P).mul hQ
      rwa [Nat.sub_add_cancel hd] at this
    by_contra hne
    exact he (isHomog_poly_coeff_sum hmul (Ne.symm hne))

private lemma exists_homotopy_vecs {n : ℕ} {F : Poly3} (hF : IsSmoothPlaneCurve n F) :
    ∃ a : Fin 3 → Fin 3 → Laurent3,
      (∀ i j, IsHomog (1 - (n : ℤ)) (a i j) ∧ OnOpen1 i (a i j)) ∧
      (∀ i, dot3 (a i) (gradVec F) = 1) := by
  have hzero : MvPolynomial.zeroLocus ℂ (jacobianIdeal F) ⊆ {0} := by
    intro v hv
    rw [Set.mem_singleton_iff]
    refine hF.2.2 v fun i => ?_
    have hmem : MvPolynomial.pderiv i F ∈ jacobianIdeal F :=
      Ideal.subset_span ⟨i, rfl⟩
    have haev : MvPolynomial.aeval v (MvPolynomial.pderiv i F) = 0 := hv _ hmem
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using haev
  have hrad : ∀ i : Fin 3, MvPolynomial.X i ∈ (jacobianIdeal F).radical := by
    intro i
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro v hv
    have hv0 : v = 0 := hzero hv
    subst hv0
    simp
  choose m hm using fun i : Fin 3 => hrad i
  set N := max (n - 1) (max (m 0) (max (m 1) (m 2)))
  have hN_ge : n - 1 ≤ N := le_max_left _ _
  have hX_mem : ∀ i : Fin 3, MvPolynomial.X i ^ N ∈ jacobianIdeal F := by
    intro i
    have hmi : m i ≤ N := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have hpow : (MvPolynomial.X i : Poly3) ^ N =
        MvPolynomial.X i ^ (N - m i) * MvPolynomial.X i ^ m i := by
      rw [← pow_add, Nat.sub_add_cancel hmi]
    rw [hpow]
    exact Ideal.mul_mem_left _ _ (hm i)
  have hA_exists : ∀ i : Fin 3, ∃ A : Fin 3 → Poly3,
      (∀ j, (A j).IsHomogeneous (N - (n - 1))) ∧
      MvPolynomial.X i ^ N = ∑ j : Fin 3, A j * MvPolynomial.pderiv j F := by
    intro i
    have hmem := (Ideal.mem_span_range_iff_exists_fun).mp (hX_mem i)
    rcases hmem with ⟨B, hB⟩
    refine ⟨fun j => MvPolynomial.homogeneousComponent (N - (n - 1)) (B j),
      fun j => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
    have hX_hom : (MvPolynomial.X i ^ N : Poly3).IsHomogeneous N := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow N
    have hcomp := congr_arg (MvPolynomial.homogeneousComponent N) hB
    rw [MvPolynomial.homogeneousComponent_eq_self hX_hom, map_sum] at hcomp
    rw [← hcomp]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact homogeneousComponent_mul_homogeneous (pderiv_isHomogeneous hF.2.1 j) hN_ge
  choose A hA_hom hA_eq using hA_exists
  refine ⟨fun i j => invX i N * polyToLaurent (A i j), ?_, ?_⟩
  · intro i j
    have hn1 : 1 ≤ n := by have := hF.1; omega
    have hdeg_eq : -(N : ℤ) + ((N - (n - 1) : ℕ) : ℤ) = 1 - (n : ℤ) := by omega
    refine ⟨hdeg_eq ▸ isHomog_mul (isHomog_invX i N) (polyToLaurent_isHomog (hA_hom i j)),
      onOpen1_mul (onOpen1_invX i N) (polyToLaurent_onOpen1 (A i j) i)⟩
  · intro i
    have h1 := congr_arg polyToLaurent (hA_eq i)
    rw [map_sum, Fin.sum_univ_three, map_mul, map_mul, map_mul] at h1
    have h2 : invX i N * polyToLaurent (MvPolynomial.X i ^ N) = 1 := by
      rw [mul_comm, polyToLaurent_X_pow_mul_invX]
    unfold dot3 gradVec
    calc invX i N * polyToLaurent (A i 0) * polyToLaurent (MvPolynomial.pderiv 0 F) +
          invX i N * polyToLaurent (A i 1) * polyToLaurent (MvPolynomial.pderiv 1 F) +
          invX i N * polyToLaurent (A i 2) * polyToLaurent (MvPolynomial.pderiv 2 F)
        = invX i N * (polyToLaurent (A i 0) * polyToLaurent (MvPolynomial.pderiv 0 F) +
            polyToLaurent (A i 1) * polyToLaurent (MvPolynomial.pderiv 1 F) +
            polyToLaurent (A i 2) * polyToLaurent (MvPolynomial.pderiv 2 F)) := by ring
      _ = invX i N * polyToLaurent (MvPolynomial.X i ^ N) := by rw [← h1]
      _ = 1 := h2

/-! ### Part 4: Vector identities, conormal class existence and uniqueness -/

private lemma dot3_cross3_self_left (u v : Fin 3 → Laurent3) :
    dot3 u (cross3 u v) = 0 := by
  unfold dot3 cross3; simp; ring

private lemma cross3_self (u : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 u u k = 0 := by
  unfold cross3; fin_cases k <;> simp <;> ring

private lemma cross3_sub_right (u v w : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 u v k - cross3 u w k = cross3 u (fun m => v m - w m) k := by
  unfold cross3; fin_cases k <;> simp <;> ring

private lemma cross3_add_right (u v w : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 u v k + cross3 u w k = cross3 u (fun m => v m + w m) k := by
  unfold cross3; fin_cases k <;> simp <;> ring

private lemma cross3_smul_right (c : Laurent3) (u v : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 u (fun m => c * v m) k = c * cross3 u v k := by
  unfold cross3; fin_cases k <;> simp <;> ring

private lemma cross3_smul_left (c : Laurent3) (u v : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 (fun m => c * u m) v k = c * cross3 u v k := by
  unfold cross3; fin_cases k <;> simp <;> ring

private lemma cross3_csmul_right (c : ℂ) (u v : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 u (fun m => c • v m) k = c • cross3 u v k := by
  unfold cross3; fin_cases k <;> simp [smul_sub]

private lemma cross3_zero_left (v : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 (fun _ => 0) v k = 0 := by
  unfold cross3; fin_cases k <;> simp

private lemma cross3_cross3_left (u v w : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 u (cross3 v w) k = dot3 u w * v k - dot3 u v * w k := by
  unfold dot3 cross3; fin_cases k <;> simp <;> ring

private lemma cross3_cross3_right (u v w : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 (cross3 u v) w k = dot3 u w * v k - dot3 v w * u k := by
  unfold dot3 cross3; fin_cases k <;> simp <;> ring

private lemma cramer_vec (u v w f : Fin 3 → Laurent3) (k : Fin 3) :
    dot3 (cross3 u v) w * f k =
      dot3 w f * cross3 u v k + dot3 u f * cross3 v w k + dot3 v f * cross3 w u k := by
  unfold dot3 cross3; fin_cases k <;> simp <;> ring

private lemma dot3_symm (u v : Fin 3 → Laurent3) : dot3 u v = dot3 v u := by
  unfold dot3; ring

private lemma cross3_antisymm (u v : Fin 3 → Laurent3) (k : Fin 3) :
    cross3 v u k = -cross3 u v k := by
  unfold cross3; fin_cases k <;> simp <;> ring

private lemma polyToLaurent_F_ne_zero {n : ℕ} {F : Poly3} (hF : IsSmoothPlaneCurve n F) :
    polyToLaurent F ≠ 0 := by
  obtain ⟨a, _, ha_dot⟩ := exists_homotopy_vecs hF
  intro h0
  have hF0 : F = 0 := by
    ext e
    have hc := polyToLaurent_coeff F (expToZ e)
    have hnn : ∀ i, 0 ≤ expToZ e i := fun i => Int.natCast_nonneg (e i)
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, if_pos hnn] at hc
    have hsym : (Finsupp.equivFunOnFinite.symm fun i => (expToZ e i).toNat) = e := by
      ext i; simp [expToZ]
    rw [hsym] at hc
    simpa using hc.symm
  have hgrad0 : ∀ j, gradVec F j = 0 := fun j => by
    unfold gradVec; rw [hF0, map_zero, map_zero]
  have hd := ha_dot 0
  unfold dot3 at hd
  simp only [hgrad0, mul_zero, add_zero] at hd
  exact zero_ne_one hd

private lemma isHomog_coordVec (k : Fin 3) : IsHomog 1 (coordVec k) := by
  unfold coordVec
  have := polyToLaurent_isHomog (MvPolynomial.isHomogeneous_X ℂ k)
  simpa using this

private lemma isHomog_gradVec {n : ℕ} {F : Poly3} (hF : IsSmoothPlaneCurve n F) (k : Fin 3) :
    IsHomog ((n : ℤ) - 1) (gradVec F k) := by
  have hn1 : 1 ≤ n := by have := hF.1; omega
  have h := polyToLaurent_isHomog (pderiv_isHomogeneous hF.2.1 k)
  have heq : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rwa [heq] at h

private lemma isHomog_cross3 {d₁ d₂ : ℤ} {u v : Fin 3 → Laurent3}
    (hu : ∀ k, IsHomog d₁ (u k)) (hv : ∀ k, IsHomog d₂ (v k)) (k : Fin 3) :
    IsHomog (d₁ + d₂) (cross3 u v k) := by
  unfold cross3
  fin_cases k <;> simp <;> exact isHomog_sub (isHomog_mul (hu _) (hv _)) (isHomog_mul (hu _) (hv _))

private lemma isHomog_dot3 {d₁ d₂ : ℤ} {u v : Fin 3 → Laurent3}
    (hu : ∀ k, IsHomog d₁ (u k)) (hv : ∀ k, IsHomog d₂ (v k)) :
    IsHomog (d₁ + d₂) (dot3 u v) :=
  isHomog_add (isHomog_add (isHomog_mul (hu 0) (hv 0)) (isHomog_mul (hu 1) (hv 1)))
    (isHomog_mul (hu 2) (hv 2))

private lemma onOpen1_cross3 {i : Fin 3} {u v : Fin 3 → Laurent3}
    (hu : ∀ k, OnOpen1 i (u k)) (hv : ∀ k, OnOpen1 i (v k)) (k : Fin 3) :
    OnOpen1 i (cross3 u v k) := by
  unfold cross3
  fin_cases k <;> simp <;> exact onOpen1_sub (onOpen1_mul (hu _) (hv _)) (onOpen1_mul (hu _) (hv _))

private lemma onOpen2_cross3 {i j : Fin 3} {u v : Fin 3 → Laurent3}
    (hu : ∀ k, OnOpen2 i j (u k)) (hv : ∀ k, OnOpen2 i j (v k)) (k : Fin 3) :
    OnOpen2 i j (cross3 u v k) := by
  unfold cross3
  fin_cases k <;> simp <;> exact onOpen2_sub (onOpen2_mul (hu _) (hv _)) (onOpen2_mul (hu _) (hv _))

private lemma onOpen2_dot3 {i j : Fin 3} {u v : Fin 3 → Laurent3}
    (hu : ∀ k, OnOpen2 i j (u k)) (hv : ∀ k, OnOpen2 i j (v k)) :
    OnOpen2 i j (dot3 u v) :=
  onOpen2_add (onOpen2_add (onOpen2_mul (hu 0) (hv 0)) (onOpen2_mul (hu 1) (hv 1)))
    (onOpen2_mul (hu 2) (hv 2))

private lemma onOpen1_dot3 {i : Fin 3} {u v : Fin 3 → Laurent3}
    (hu : ∀ k, OnOpen1 i (u k)) (hv : ∀ k, OnOpen1 i (v k)) :
    OnOpen1 i (dot3 u v) :=
  onOpen1_add (onOpen1_add (onOpen1_mul (hu 0) (hv 0)) (onOpen1_mul (hu 1) (hv 1)))
    (onOpen1_mul (hu 2) (hv 2))

private lemma conormal_class_of_homotopy {n : ℕ} {F : Poly3} (hF : IsSmoothPlaneCurve n F)
    {a : Fin 3 → Fin 3 → Laurent3}
    (ha : ∀ i j, IsHomog (1 - (n : ℤ)) (a i j) ∧ OnOpen1 i (a i j))
    (ha_dot : ∀ i, dot3 (a i) (gradVec F) = 1) :
    IsConormalConnectingClass n F (-((n : ℂ) • dot3 (a 0) (cross3 (a 1) (a 2)))) := by
  let t : Fin 3 → Fin 3 → Laurent3 := fun i => cross3 coordVec (a i)
  let σ12 : Laurent3 := -dot3 (cross3 (a 1) (a 2)) coordVec
  let σ02 : Laurent3 := -dot3 (cross3 (a 0) (a 2)) coordVec
  let σ01 : Laurent3 := -dot3 (cross3 (a 0) (a 1)) coordVec
  let ω : Laurent3 := dot3 (a 0) (cross3 (a 1) (a 2))
  have heul : dot3 (gradVec F) coordVec = (n : ℂ) • polyToLaurent F := by
    rw [dot3_symm]; exact euler_identity_laurent hF.2.1
  have hω_hom : IsHomog (3 - 3 * (n : ℤ)) ω := by
    have h1 := isHomog_dot3 (fun k => (ha 0 k).1)
      (isHomog_cross3 (fun k => (ha 1 k).1) (fun k => (ha 2 k).1))
    have heq : 1 - (n : ℤ) + (1 - (n : ℤ) + (1 - (n : ℤ))) = 3 - 3 * (n : ℤ) := by ring
    rwa [heq] at h1
  refine ⟨isHomog_neg (isHomog_smul _ hω_hom), t, σ12, σ02, σ01, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    have h1 := isHomog_cross3 isHomog_coordVec (fun m => (ha i m).1) k
    have heq : (1 : ℤ) + (1 - (n : ℤ)) = 2 - (n : ℤ) := by ring
    exact ⟨heq ▸ h1, onOpen1_cross3 (fun m => polyToLaurent_onOpen1 _ i) (fun m => (ha i m).2) k⟩
  · intro i
    refine ⟨0, isHomog_zero _, onOpen1_zero i, ?_⟩
    rw [mul_zero]
    exact dot3_cross3_self_left coordVec (a i)
  · intro i k
    refine ⟨(-(n : ℂ)) • a i k, isHomog_smul _ (ha i k).1, onOpen1_smul _ (ha i k).2, ?_⟩
    dsimp [t]
    rw [cross3_cross3_left, dot3_symm (gradVec F) (a i), ha_dot i, one_mul, heul]
    rw [smul_mul_assoc, mul_smul_comm, neg_smul]
    ring
  · have h1 := isHomog_neg (isHomog_dot3
      (isHomog_cross3 (fun m => (ha 1 m).1) (fun m => (ha 2 m).1)) isHomog_coordVec)
    have heq : 1 - (n : ℤ) + (1 - (n : ℤ)) + 1 = 3 - 2 * (n : ℤ) := by ring
    exact heq ▸ h1
  · exact onOpen2_neg (onOpen2_dot3
      (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 1 m).2)
        (fun m => onOpen1_to_onOpen2_right (ha 2 m).2))
      (fun m => polyToLaurent_onOpen2 _ 1 2))
  · have h1 := isHomog_neg (isHomog_dot3
      (isHomog_cross3 (fun m => (ha 0 m).1) (fun m => (ha 2 m).1)) isHomog_coordVec)
    have heq : 1 - (n : ℤ) + (1 - (n : ℤ)) + 1 = 3 - 2 * (n : ℤ) := by ring
    exact heq ▸ h1
  · exact onOpen2_neg (onOpen2_dot3
      (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2)
        (fun m => onOpen1_to_onOpen2_right (ha 2 m).2))
      (fun m => polyToLaurent_onOpen2 _ 0 2))
  · have h1 := isHomog_neg (isHomog_dot3
      (isHomog_cross3 (fun m => (ha 0 m).1) (fun m => (ha 1 m).1)) isHomog_coordVec)
    have heq : 1 - (n : ℤ) + (1 - (n : ℤ)) + 1 = 3 - 2 * (n : ℤ) := by ring
    exact heq ▸ h1
  · exact onOpen2_neg (onOpen2_dot3
      (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2)
        (fun m => onOpen1_to_onOpen2_right (ha 1 m).2))
      (fun m => polyToLaurent_onOpen2 _ 0 1))
  · intro k
    have hhom : IsHomog (2 - 2 * (n : ℤ)) ((n : ℂ) • cross3 (a 1) (a 2) k) := by
      have h1 := isHomog_smul (n : ℂ) (isHomog_cross3 (fun m => (ha 1 m).1) (fun m => (ha 2 m).1) k)
      have heq : 1 - (n : ℤ) + (1 - (n : ℤ)) = 2 - 2 * (n : ℤ) := by ring
      rwa [heq] at h1
    refine ⟨(n : ℂ) • cross3 (a 1) (a 2) k, hhom,
      onOpen2_smul _ (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 1 m).2)
        (fun m => onOpen1_to_onOpen2_right (ha 2 m).2) k), ?_⟩
    have hc := cramer_vec (a 1) (a 2) coordVec (gradVec F) k
    rw [ha_dot 1, ha_dot 2, one_mul, one_mul, dot3_symm coordVec (gradVec F), heul,
      cross3_antisymm coordVec (a 2) k, smul_mul_assoc, ← mul_smul_comm] at hc
    dsimp [t, σ12]
    linear_combination hc
  · intro k
    have hhom : IsHomog (2 - 2 * (n : ℤ)) ((n : ℂ) • cross3 (a 0) (a 2) k) := by
      have h1 := isHomog_smul (n : ℂ) (isHomog_cross3 (fun m => (ha 0 m).1) (fun m => (ha 2 m).1) k)
      have heq : 1 - (n : ℤ) + (1 - (n : ℤ)) = 2 - 2 * (n : ℤ) := by ring
      rwa [heq] at h1
    refine ⟨(n : ℂ) • cross3 (a 0) (a 2) k, hhom,
      onOpen2_smul _ (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2)
        (fun m => onOpen1_to_onOpen2_right (ha 2 m).2) k), ?_⟩
    have hc := cramer_vec (a 0) (a 2) coordVec (gradVec F) k
    rw [ha_dot 0, ha_dot 2, one_mul, one_mul, dot3_symm coordVec (gradVec F), heul,
      cross3_antisymm coordVec (a 2) k, smul_mul_assoc, ← mul_smul_comm] at hc
    dsimp [t, σ02]
    linear_combination hc
  · intro k
    have hhom : IsHomog (2 - 2 * (n : ℤ)) ((n : ℂ) • cross3 (a 0) (a 1) k) := by
      have h1 := isHomog_smul (n : ℂ) (isHomog_cross3 (fun m => (ha 0 m).1) (fun m => (ha 1 m).1) k)
      have heq : 1 - (n : ℤ) + (1 - (n : ℤ)) = 2 - 2 * (n : ℤ) := by ring
      rwa [heq] at h1
    refine ⟨(n : ℂ) • cross3 (a 0) (a 1) k, hhom,
      onOpen2_smul _ (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2)
        (fun m => onOpen1_to_onOpen2_right (ha 1 m).2) k), ?_⟩
    have hc := cramer_vec (a 0) (a 1) coordVec (gradVec F) k
    rw [ha_dot 0, ha_dot 1, one_mul, one_mul, dot3_symm coordVec (gradVec F), heul,
      cross3_antisymm coordVec (a 1) k, smul_mul_assoc, ← mul_smul_comm] at hc
    dsimp [t, σ01]
    linear_combination hc
  · have hdet : ∀ k : Fin 3, ω * gradVec F k =
        cross3 (a 1) (a 2) k - cross3 (a 0) (a 2) k + cross3 (a 0) (a 1) k := by
      intro k
      have hc := cramer_vec (a 1) (a 2) (a 0) (gradVec F) k
      rw [ha_dot 0, ha_dot 1, ha_dot 2, one_mul, one_mul, one_mul,
        cross3_antisymm (a 0) (a 2) k, dot3_symm (cross3 (a 1) (a 2)) (a 0)] at hc
      change ω * gradVec F k = _
      linear_combination hc
    dsimp [σ12, σ02, σ01]
    rw [mul_neg, mul_smul_comm, ← smul_mul_assoc, ← heul]
    have hdot_mul : dot3 (gradVec F) coordVec * ω =
        (ω * gradVec F 0) * coordVec 0 + (ω * gradVec F 1) * coordVec 1 +
          (ω * gradVec F 2) * coordVec 2 := by
      unfold dot3; ring
    rw [hdot_mul, hdet 0, hdet 1, hdet 2]
    unfold dot3; ring

private lemma conormal_class_unique {n : ℕ} {F : Poly3} (hF : IsSmoothPlaneCurve n F)
    {h₁ h₂ : Laurent3} (hh₁ : IsConormalConnectingClass n F h₁)
    (hh₂ : IsConormalConnectingClass n F h₂) :
    IsCech2Coboundary (3 - 3 * (n : ℤ)) (h₁ - h₂) := by
  obtain ⟨a, ha, ha_dot⟩ := exists_homotopy_vecs hF
  rcases hh₁ with ⟨_, t₁, σ12₁, σ02₁, σ01₁, ht₁, _, hcross₁,
    _, _, _, _, _, _, hw12₁, hw02₁, hw01₁, hdel₁⟩
  rcases hh₂ with ⟨_, t₂, σ12₂, σ02₂, σ01₂, ht₂, _, hcross₂,
    _, _, _, _, _, _, hw12₂, hw02₂, hw01₂, hdel₂⟩
  choose r₁ hr₁_hom hr₁_op hr₁_eq using hcross₁
  choose r₂ hr₂_hom hr₂_op hr₂_eq using hcross₂
  choose w12₁ hw12₁_hom hw12₁_op hw12₁_eq using hw12₁
  choose w02₁ hw02₁_hom hw02₁_op hw02₁_eq using hw02₁
  choose w01₁ hw01₁_hom hw01₁_op hw01₁_eq using hw01₁
  choose w12₂ hw12₂_hom hw12₂_op hw12₂_eq using hw12₂
  choose w02₂ hw02₂_hom hw02₂_op hw02₂_eq using hw02₂
  choose w01₂ hw01₂_hom hw01₂_op hw01₂_eq using hw01₂
  let dt : Fin 3 → Fin 3 → Laurent3 := fun i k => t₁ i k - t₂ i k
  let c : Fin 3 → Laurent3 := fun i => dot3 (a i) (dt i)
  have hdt_mod : ∀ i k, ∃ u : Laurent3, IsHomog (2 - 2 * (n : ℤ)) u ∧ OnOpen1 i u ∧
      dt i k - c i * gradVec F k = polyToLaurent F * u := by
    intro i k
    let dr : Fin 3 → Laurent3 := fun m => r₁ i m - r₂ i m
    have hcross_dt : cross3 (gradVec F) (dt i) = fun m => polyToLaurent F * dr m := by
      funext m
      rw [← cross3_sub_right]
      dsimp [dr]
      linear_combination hr₁_eq i m - hr₂_eq i m
    refine ⟨cross3 dr (a i) k, ?_, ?_, ?_⟩
    · have h1 := isHomog_cross3 (fun m => isHomog_sub (hr₁_hom i m) (hr₂_hom i m))
        (fun m => (ha i m).1) k
      have heq : 1 - (n : ℤ) + (1 - (n : ℤ)) = 2 - 2 * (n : ℤ) := by ring
      exact heq ▸ h1
    · exact onOpen1_cross3 (fun m => onOpen1_sub (hr₁_op i m) (hr₂_op i m))
        (fun m => (ha i m).2) k
    · have hid := cross3_cross3_right (gradVec F) (dt i) (a i) k
      rw [dot3_symm (gradVec F) (a i), ha_dot i, one_mul, dot3_symm (dt i) (a i),
        hcross_dt, cross3_smul_left] at hid
      change dt i k - c i * gradVec F k = _
      linear_combination -hid
  choose u hu_hom hu_op hu_eq using hdt_mod
  have hq_step : ∀ (i j : Fin 3) (σ₁ σ₂ : Laurent3) (w₁ w₂ : Fin 3 → Laurent3),
      (∀ k, IsHomog (2 - 2 * (n : ℤ)) (w₁ k) ∧ OnOpen2 i j (w₁ k) ∧
        t₁ j k - t₁ i k - σ₁ * gradVec F k = polyToLaurent F * w₁ k) →
      (∀ k, IsHomog (2 - 2 * (n : ℤ)) (w₂ k) ∧ OnOpen2 i j (w₂ k) ∧
        t₂ j k - t₂ i k - σ₂ * gradVec F k = polyToLaurent F * w₂ k) →
      ∃ q : Laurent3, IsHomog (3 - 3 * (n : ℤ)) q ∧ OnOpen2 i j q ∧
        (σ₁ - σ₂) - (c j - c i) = polyToLaurent F * q := by
    intro i j σ₁ σ₂ w₁ w₂ hw₁ hw₂
    let diffVec : Fin 3 → Laurent3 := fun k => (u j k - u i k) - (w₁ k - w₂ k)
    refine ⟨dot3 (a i) diffVec, ?_, ?_, ?_⟩
    · have h1 := isHomog_dot3 (fun k => (ha i k).1) (fun k =>
        isHomog_sub (isHomog_sub (hu_hom j k) (hu_hom i k)) (isHomog_sub (hw₁ k).1 (hw₂ k).1))
      have heq : 1 - (n : ℤ) + (2 - 2 * (n : ℤ)) = 3 - 3 * (n : ℤ) := by ring
      exact heq ▸ h1
    · exact onOpen2_dot3 (fun k => onOpen1_to_onOpen2_left (ha i k).2) (fun k =>
        onOpen2_sub (onOpen2_sub (onOpen1_to_onOpen2_right (hu_op j k))
          (onOpen1_to_onOpen2_left (hu_op i k))) (onOpen2_sub (hw₁ k).2.1 (hw₂ k).2.1))
    · have hcoord : ∀ k, ((σ₁ - σ₂) - (c j - c i)) * gradVec F k =
          polyToLaurent F * diffVec k := fun k => by
        dsimp [diffVec]
        have e1 := (hw₁ k).2.2
        have e2 := (hw₂ k).2.2
        have e3 := hu_eq j k
        have e4 := hu_eq i k
        dsimp [dt] at e3 e4
        linear_combination e3 - e4 - e1 + e2
      have hdot := ha_dot i
      unfold dot3 at hdot ⊢
      calc (σ₁ - σ₂) - (c j - c i)
          = ((σ₁ - σ₂) - (c j - c i)) *
              (a i 0 * gradVec F 0 + a i 1 * gradVec F 1 + a i 2 * gradVec F 2) := by
            rw [hdot, mul_one]
        _ = a i 0 * (((σ₁ - σ₂) - (c j - c i)) * gradVec F 0) +
            a i 1 * (((σ₁ - σ₂) - (c j - c i)) * gradVec F 1) +
            a i 2 * (((σ₁ - σ₂) - (c j - c i)) * gradVec F 2) := by ring
        _ = a i 0 * (polyToLaurent F * diffVec 0) +
            a i 1 * (polyToLaurent F * diffVec 1) +
            a i 2 * (polyToLaurent F * diffVec 2) := by rw [hcoord 0, hcoord 1, hcoord 2]
        _ = polyToLaurent F * (a i 0 * diffVec 0 + a i 1 * diffVec 1 + a i 2 * diffVec 2) := by
            ring
  obtain ⟨q12, hq12, oq12, eq12⟩ := hq_step 1 2 σ12₁ σ12₂ w12₁ w12₂
    (fun k => ⟨hw12₁_hom k, hw12₁_op k, hw12₁_eq k⟩)
    (fun k => ⟨hw12₂_hom k, hw12₂_op k, hw12₂_eq k⟩)
  obtain ⟨q02, hq02, oq02, eq02⟩ := hq_step 0 2 σ02₁ σ02₂ w02₁ w02₂
    (fun k => ⟨hw02₁_hom k, hw02₁_op k, hw02₁_eq k⟩)
    (fun k => ⟨hw02₂_hom k, hw02₂_op k, hw02₂_eq k⟩)
  obtain ⟨q01, hq01, oq01, eq01⟩ := hq_step 0 1 σ01₁ σ01₂ w01₁ w01₂
    (fun k => ⟨hw01₁_hom k, hw01₁_op k, hw01₁_eq k⟩)
    (fun k => ⟨hw01₂_hom k, hw01₂_op k, hw01₂_eq k⟩)
  have hmul_eq : polyToLaurent F * ((h₁ - h₂) - (q12 - q02 + q01)) = 0 := by
    linear_combination hdel₁ - hdel₂ + eq12 - eq02 + eq01
  have hdiff : (h₁ - h₂) - (q12 - q02 + q01) = 0 :=
    ((laurent_mul_eq_zero_iff _ _).mp hmul_eq).resolve_left (polyToLaurent_F_ne_zero hF)
  exact ⟨q12, q02, q01, hq12, oq12, hq02, oq02, hq01, oq01, sub_eq_zero.mp hdiff⟩

/-! ### Part 5: Koszul–Čech exact 1-dimensionality and non-vanishing -/

private lemma omega_annihilated {n : ℕ} {F : Poly3}
    {a : Fin 3 → Fin 3 → Laurent3}
    (ha : ∀ i j, IsHomog (1 - (n : ℤ)) (a i j) ∧ OnOpen1 i (a i j))
    (ha_dot : ∀ i, dot3 (a i) (gradVec F) = 1) (k : Fin 3) :
    IsCech2Coboundary (2 - 2 * (n : ℤ))
      (gradVec F k * dot3 (a 0) (cross3 (a 1) (a 2))) := by
  have hdet : gradVec F k * dot3 (a 0) (cross3 (a 1) (a 2)) =
      cross3 (a 1) (a 2) k - cross3 (a 0) (a 2) k + cross3 (a 0) (a 1) k := by
    have hc := cramer_vec (a 1) (a 2) (a 0) (gradVec F) k
    rw [ha_dot 0, ha_dot 1, ha_dot 2, one_mul, one_mul, one_mul,
      cross3_antisymm (a 0) (a 2) k, dot3_symm (cross3 (a 1) (a 2)) (a 0)] at hc
    linear_combination hc
  have heq : 1 - (n : ℤ) + (1 - (n : ℤ)) = 2 - 2 * (n : ℤ) := by ring
  refine ⟨cross3 (a 1) (a 2) k, cross3 (a 0) (a 2) k, cross3 (a 0) (a 1) k,
    heq ▸ isHomog_cross3 (fun m => (ha 1 m).1) (fun m => (ha 2 m).1) k,
    onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 1 m).2)
      (fun m => onOpen1_to_onOpen2_right (ha 2 m).2) k,
    heq ▸ isHomog_cross3 (fun m => (ha 0 m).1) (fun m => (ha 2 m).1) k,
    onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2)
      (fun m => onOpen1_to_onOpen2_right (ha 2 m).2) k,
    heq ▸ isHomog_cross3 (fun m => (ha 0 m).1) (fun m => (ha 1 m).1) k,
    onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2)
      (fun m => onOpen1_to_onOpen2_right (ha 1 m).2) k, hdet⟩

private lemma omega_not_coboundary {n : ℕ} {F : Poly3} (hF : IsSmoothPlaneCurve n F)
    {a : Fin 3 → Fin 3 → Laurent3}
    (ha : ∀ i j, IsHomog (1 - (n : ℤ)) (a i j) ∧ OnOpen1 i (a i j))
    (ha_dot : ∀ i, dot3 (a i) (gradVec F) = 1) :
    ¬ IsCech2Coboundary (3 - 3 * (n : ℤ)) (dot3 (a 0) (cross3 (a 1) (a 2))) := by
  rintro ⟨r12, r02, r01, hr12, or12, hr02, or02, hr01, or01, hω⟩
  let U12 : Fin 3 → Laurent3 := fun k => cross3 (a 1) (a 2) k - r12 * gradVec F k
  let U02 : Fin 3 → Laurent3 := fun k => cross3 (a 0) (a 2) k - r02 * gradVec F k
  let U01 : Fin 3 → Laurent3 := fun k => cross3 (a 0) (a 1) k - r01 * gradVec F k
  have hdeg1 : 1 - (n : ℤ) + (1 - (n : ℤ)) = 2 - 2 * (n : ℤ) := by ring
  have hdeg2 : 3 - 3 * (n : ℤ) + ((n : ℤ) - 1) = 2 - 2 * (n : ℤ) := by ring
  have hZ_exists : ∀ k : Fin 3, ∃ Z : Fin 3 → Laurent3,
      (∀ i, IsHomog (2 - 2 * (n : ℤ)) (Z i) ∧ OnOpen1 i (Z i)) ∧
      Z 2 - Z 1 = U12 k ∧ Z 2 - Z 0 = U02 k ∧ Z 1 - Z 0 = U01 k := by
    intro k
    have hcoc : U12 k - U02 k + U01 k = 0 := by
      have hc := cramer_vec (a 1) (a 2) (a 0) (gradVec F) k
      rw [ha_dot 0, ha_dot 1, ha_dot 2, one_mul, one_mul, one_mul,
        cross3_antisymm (a 0) (a 2) k, dot3_symm (cross3 (a 1) (a 2)) (a 0)] at hc
      have hωk : dot3 (a 0) (cross3 (a 1) (a 2)) * gradVec F k =
          (r12 - r02 + r01) * gradVec F k := congr_arg (· * gradVec F k) hω
      dsimp [U12, U02, U01]
      linear_combination -hc + hωk
    refine cech1_vanish ?_ ?_ ?_ hcoc
    · exact ⟨isHomog_sub (hdeg1 ▸ isHomog_cross3 (fun m => (ha 1 m).1) (fun m => (ha 2 m).1) k)
          (hdeg2 ▸ isHomog_mul hr12 (isHomog_gradVec hF k)),
        onOpen2_sub (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 1 m).2)
          (fun m => onOpen1_to_onOpen2_right (ha 2 m).2) k)
          (onOpen2_mul or12 (polyToLaurent_onOpen2 _ 1 2))⟩
    · exact ⟨isHomog_sub (hdeg1 ▸ isHomog_cross3 (fun m => (ha 0 m).1) (fun m => (ha 2 m).1) k)
          (hdeg2 ▸ isHomog_mul hr02 (isHomog_gradVec hF k)),
        onOpen2_sub (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2)
          (fun m => onOpen1_to_onOpen2_right (ha 2 m).2) k)
          (onOpen2_mul or02 (polyToLaurent_onOpen2 _ 0 2))⟩
    · exact ⟨isHomog_sub (hdeg1 ▸ isHomog_cross3 (fun m => (ha 0 m).1) (fun m => (ha 1 m).1) k)
          (hdeg2 ▸ isHomog_mul hr01 (isHomog_gradVec hF k)),
        onOpen2_sub (onOpen2_cross3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2)
          (fun m => onOpen1_to_onOpen2_right (ha 1 m).2) k)
          (onOpen2_mul or01 (polyToLaurent_onOpen2 _ 0 1))⟩
  choose Zc hZc_prop hZc12 hZc02 hZc01 using hZ_exists
  let Z : Fin 3 → Fin 3 → Laurent3 := fun i k => Zc k i
  let W : Fin 3 → Fin 3 → Laurent3 := fun i k => a i k + cross3 (gradVec F) (Z i) k
  have hW_zero : ∀ k : Fin 3, W 0 k = 0 := by
    intro k
    have hdegW : ((n : ℤ) - 1) + (2 - 2 * (n : ℤ)) = 1 - (n : ℤ) := by ring
    have hW_prop : ∀ i, IsHomog (1 - (n : ℤ)) (W i k) ∧ OnOpen1 i (W i k) := fun i =>
      ⟨isHomog_add (ha i k).1 (hdegW ▸ isHomog_cross3 (isHomog_gradVec hF)
          (fun m => (hZc_prop m i).1) k),
        onOpen1_add (ha i k).2 (onOpen1_cross3 (fun m => polyToLaurent_onOpen1 _ i)
          (fun m => (hZc_prop m i).2) k)⟩
    have hW01 : W 1 k - W 0 k = 0 := by
      have hlin : cross3 (gradVec F) (Z 1) k - cross3 (gradVec F) (Z 0) k =
          cross3 (gradVec F) U01 k := by
        rw [cross3_sub_right]
        have : (fun m => Z 1 m - Z 0 m) = U01 := funext hZc01
        rw [this]
      have hcr : cross3 (gradVec F) U01 k = a 0 k - a 1 k := by
        have h1 : cross3 (gradVec F) U01 k =
            cross3 (gradVec F) (cross3 (a 0) (a 1)) k -
            r01 * cross3 (gradVec F) (gradVec F) k := by
          rw [← cross3_smul_right, cross3_sub_right]
        rw [h1, cross3_self, mul_zero, sub_zero, cross3_cross3_left,
          dot3_symm (gradVec F) (a 1), ha_dot 1, dot3_symm (gradVec F) (a 0), ha_dot 0,
          one_mul, one_mul]
      dsimp [W]
      linear_combination hlin + hcr
    have hW02 : W 2 k - W 0 k = 0 := by
      have hlin : cross3 (gradVec F) (Z 2) k - cross3 (gradVec F) (Z 0) k =
          cross3 (gradVec F) U02 k := by
        rw [cross3_sub_right]
        have : (fun m => Z 2 m - Z 0 m) = U02 := funext hZc02
        rw [this]
      have hcr : cross3 (gradVec F) U02 k = a 0 k - a 2 k := by
        have h1 : cross3 (gradVec F) U02 k =
            cross3 (gradVec F) (cross3 (a 0) (a 2)) k -
            r02 * cross3 (gradVec F) (gradVec F) k := by
          rw [← cross3_smul_right, cross3_sub_right]
        rw [h1, cross3_self, mul_zero, sub_zero, cross3_cross3_left,
          dot3_symm (gradVec F) (a 2), ha_dot 2, dot3_symm (gradVec F) (a 0), ha_dot 0,
          one_mul, one_mul]
      dsimp [W]
      linear_combination hlin + hcr
    have hneg : 1 - (n : ℤ) < 0 := by have := hF.1; omega
    exact cech0_of_neg_deg hneg hW_prop hW01 hW02 0
  have hdot0 : dot3 (gradVec F) (W 0) = 0 := by
    unfold dot3; simp [hW_zero]
  have hdot1 : dot3 (gradVec F) (W 0) = 1 := by
    have hlin : dot3 (gradVec F) (W 0) =
        dot3 (gradVec F) (a 0) + dot3 (gradVec F) (cross3 (gradVec F) (Z 0)) := by
      dsimp [W, dot3]; ring
    rw [hlin, dot3_cross3_self_left, add_zero, dot3_symm, ha_dot 0]
  exact zero_ne_one (hdot0.symm.trans hdot1)

private lemma koszul_cech_kernel_iff {n : ℕ} {F : Poly3} (hF : IsSmoothPlaneCurve n F)
    {a : Fin 3 → Fin 3 → Laurent3}
    (ha : ∀ i j, IsHomog (1 - (n : ℤ)) (a i j) ∧ OnOpen1 i (a i j))
    (ha_dot : ∀ i, dot3 (a i) (gradVec F) = 1)
    {h : Laurent3} (_hh : IsHomog (3 - 3 * (n : ℤ)) h) :
    (∀ k : Fin 3, IsCech2Coboundary (2 - 2 * (n : ℤ)) (gradVec F k * h)) ↔
      ∃ lam : ℂ, IsCech2Coboundary (3 - 3 * (n : ℤ))
        (h - lam • dot3 (a 0) (cross3 (a 1) (a 2))) := by
  let ω := dot3 (a 0) (cross3 (a 1) (a 2))
  constructor
  · intro hall
    choose u12 u02 u01 hu12 ou12 hu02 ou02 hu01 ou01 hu_eq using hall
    let v12 : Fin 3 → Laurent3 := cross3 (gradVec F) u12
    let v02 : Fin 3 → Laurent3 := cross3 (gradVec F) u02
    let v01 : Fin 3 → Laurent3 := cross3 (gradVec F) u01
    have hdeg_v : ((n : ℤ) - 1) + (2 - 2 * (n : ℤ)) = 1 - (n : ℤ) := by ring
    have hw_exists : ∀ k : Fin 3, ∃ w : Fin 3 → Laurent3,
        (∀ i, IsHomog (1 - (n : ℤ)) (w i) ∧ OnOpen1 i (w i)) ∧
        w 2 - w 1 = v12 k ∧ w 2 - w 0 = v02 k ∧ w 1 - w 0 = v01 k := by
      intro k
      have hcoc : v12 k - v02 k + v01 k = 0 := by
        dsimp [v12, v02, v01]
        rw [cross3_sub_right, cross3_add_right]
        have heq_f : (fun m => u12 m - u02 m + u01 m) = fun m => h * gradVec F m := by
          funext m; rw [← hu_eq m]; ring
        rw [heq_f, cross3_smul_right, cross3_self, mul_zero]
      refine cech1_vanish ?_ ?_ ?_ hcoc
      · exact ⟨hdeg_v ▸ isHomog_cross3 (isHomog_gradVec hF) hu12 k,
          onOpen2_cross3 (fun m => polyToLaurent_onOpen2 _ 1 2) ou12 k⟩
      · exact ⟨hdeg_v ▸ isHomog_cross3 (isHomog_gradVec hF) hu02 k,
          onOpen2_cross3 (fun m => polyToLaurent_onOpen2 _ 0 2) ou02 k⟩
      · exact ⟨hdeg_v ▸ isHomog_cross3 (isHomog_gradVec hF) hu01 k,
          onOpen2_cross3 (fun m => polyToLaurent_onOpen2 _ 0 1) ou01 k⟩
    choose wc hwc_prop hwc12 hwc02 hwc01 using hw_exists
    let w : Fin 3 → Fin 3 → Laurent3 := fun i k => wc k i
    let s : Fin 3 → Laurent3 := fun i => dot3 (gradVec F) (w i)
    have hdeg_s : ((n : ℤ) - 1) + (1 - (n : ℤ)) = 0 := by ring
    have hs_prop : ∀ i, IsHomog 0 (s i) ∧ OnOpen1 i (s i) := fun i =>
      ⟨hdeg_s ▸ isHomog_dot3 (isHomog_gradVec hF) (fun k => (hwc_prop k i).1),
        onOpen1_dot3 (fun k => polyToLaurent_onOpen1 _ i) (fun k => (hwc_prop k i).2)⟩
    have hs01 : s 1 - s 0 = 0 := by
      have hlin : s 1 - s 0 = dot3 (gradVec F) v01 := by
        dsimp [s, w, dot3]
        linear_combination gradVec F 0 * hwc01 0 + gradVec F 1 * hwc01 1 + gradVec F 2 * hwc01 2
      rw [hlin]; exact dot3_cross3_self_left _ _
    have hs02 : s 2 - s 0 = 0 := by
      have hlin : s 2 - s 0 = dot3 (gradVec F) v02 := by
        dsimp [s, w, dot3]
        linear_combination gradVec F 0 * hwc02 0 + gradVec F 1 * hwc02 1 + gradVec F 2 * hwc02 2
      rw [hlin]; exact dot3_cross3_self_left _ _
    obtain ⟨lam, hlam⟩ := cech0_deg_zero hs_prop hs01 hs02
    let w' : Fin 3 → Fin 3 → Laurent3 := fun i k => w i k - lam • a i k
    let z : Fin 3 → Fin 3 → Laurent3 := fun i => cross3 (w' i) (a i)
    have hw'_prop : ∀ i k, IsHomog (1 - (n : ℤ)) (w' i k) ∧ OnOpen1 i (w' i k) := fun i k =>
      ⟨isHomog_sub (hwc_prop k i).1 (isHomog_smul _ (ha i k).1),
        onOpen1_sub (hwc_prop k i).2 (onOpen1_smul _ (ha i k).2)⟩
    have hdeg_z : 1 - (n : ℤ) + (1 - (n : ℤ)) = 2 - 2 * (n : ℤ) := by ring
    have hz_prop : ∀ i k, IsHomog (2 - 2 * (n : ℤ)) (z i k) ∧ OnOpen1 i (z i k) := fun i k =>
      ⟨hdeg_z ▸ isHomog_cross3 (fun m => (hw'_prop i m).1) (fun m => (ha i m).1) k,
        onOpen1_cross3 (fun m => (hw'_prop i m).2) (fun m => (ha i m).2) k⟩
    have hcross_z : ∀ i k, cross3 (gradVec F) (z i) k = w' i k := fun i k => by
      dsimp [z]
      rw [cross3_cross3_left, dot3_symm (gradVec F) (a i), ha_dot i, one_mul]
      have hdw' : dot3 (gradVec F) (w' i) = 0 := by
        have hlin : dot3 (gradVec F) (w' i) = s i - lam • dot3 (gradVec F) (a i) := by
          dsimp [w', s, dot3]; simp [mul_sub]; ring
        rw [hlin, dot3_symm (gradVec F) (a i), ha_dot i, hlam i, sub_self]
      rw [hdw', zero_mul, sub_zero]
    let D12 : Fin 3 → Laurent3 := fun k => u12 k - (z 2 k - z 1 k) + lam • cross3 (a 1) (a 2) k
    let D02 : Fin 3 → Laurent3 := fun k => u02 k - (z 2 k - z 0 k) + lam • cross3 (a 0) (a 2) k
    let D01 : Fin 3 → Laurent3 := fun k => u01 k - (z 1 k - z 0 k) + lam • cross3 (a 0) (a 1) k
    have hcross_D : ∀ (i j : Fin 3) (u_ij : Fin 3 → Laurent3),
        (∀ k, w j k - w i k = cross3 (gradVec F) u_ij k) →
        ∀ k, cross3 (gradVec F) (fun m => u_ij m - (z j m - z i m) +
          lam • cross3 (a i) (a j) m) k = 0 := by
      intro i j u_ij hwij k
      rw [← cross3_add_right, ← cross3_sub_right, ← cross3_sub_right, cross3_csmul_right,
        hcross_z j k, hcross_z i k, cross3_cross3_left,
        dot3_symm (gradVec F) (a j), ha_dot j, dot3_symm (gradVec F) (a i), ha_dot i,
        one_mul, one_mul, ← hwij k]
      dsimp [w']
      rw [smul_sub]
      ring
    have hD_collinear : ∀ (i : Fin 3) (D : Fin 3 → Laurent3),
        (∀ k, cross3 (gradVec F) D k = 0) →
        ∀ k, D k = dot3 (a i) D * gradVec F k := by
      intro i D hD k
      have hid := cross3_cross3_right (gradVec F) D (a i) k
      have hcr0 : cross3 (cross3 (gradVec F) D) (a i) k = 0 := by
        have : cross3 (gradVec F) D = fun _ => 0 := funext hD
        rw [this, cross3_zero_left]
      rw [hcr0, dot3_symm (gradVec F) (a i), ha_dot i, one_mul, dot3_symm D (a i)] at hid
      exact sub_eq_zero.mp hid.symm
    let r12 : Laurent3 := dot3 (a 1) D12
    let r02 : Laurent3 := dot3 (a 0) D02
    let r01 : Laurent3 := dot3 (a 0) D01
    have hD12_eq : ∀ k, D12 k = r12 * gradVec F k :=
      hD_collinear 1 D12 (hcross_D 1 2 u12 hwc12)
    have hD02_eq : ∀ k, D02 k = r02 * gradVec F k :=
      hD_collinear 0 D02 (hcross_D 0 2 u02 hwc02)
    have hD01_eq : ∀ k, D01 k = r01 * gradVec F k :=
      hD_collinear 0 D01 (hcross_D 0 1 u01 hwc01)
    have hdeg_r : 1 - (n : ℤ) + (2 - 2 * (n : ℤ)) = 3 - 3 * (n : ℤ) := by ring
    refine ⟨-lam, r12, r02, r01, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hdeg_r ▸ isHomog_dot3 (fun m => (ha 1 m).1) (fun m =>
        isHomog_add (isHomog_sub (hu12 m) (isHomog_sub (hz_prop 2 m).1 (hz_prop 1 m).1))
          (isHomog_smul _ (hdeg_z ▸ isHomog_cross3 (fun t => (ha 1 t).1) (fun t => (ha 2 t).1) m)))
    · exact onOpen2_dot3 (fun m => onOpen1_to_onOpen2_left (ha 1 m).2) (fun m =>
        onOpen2_add (onOpen2_sub (ou12 m) (onOpen2_sub (onOpen1_to_onOpen2_right (hz_prop 2 m).2)
          (onOpen1_to_onOpen2_left (hz_prop 1 m).2)))
          (onOpen2_smul _ (onOpen2_cross3 (fun t => onOpen1_to_onOpen2_left (ha 1 t).2)
            (fun t => onOpen1_to_onOpen2_right (ha 2 t).2) m)))
    · exact hdeg_r ▸ isHomog_dot3 (fun m => (ha 0 m).1) (fun m =>
        isHomog_add (isHomog_sub (hu02 m) (isHomog_sub (hz_prop 2 m).1 (hz_prop 0 m).1))
          (isHomog_smul _ (hdeg_z ▸ isHomog_cross3 (fun t => (ha 0 t).1) (fun t => (ha 2 t).1) m)))
    · exact onOpen2_dot3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2) (fun m =>
        onOpen2_add (onOpen2_sub (ou02 m) (onOpen2_sub (onOpen1_to_onOpen2_right (hz_prop 2 m).2)
          (onOpen1_to_onOpen2_left (hz_prop 0 m).2)))
          (onOpen2_smul _ (onOpen2_cross3 (fun t => onOpen1_to_onOpen2_left (ha 0 t).2)
            (fun t => onOpen1_to_onOpen2_right (ha 2 t).2) m)))
    · exact hdeg_r ▸ isHomog_dot3 (fun m => (ha 0 m).1) (fun m =>
        isHomog_add (isHomog_sub (hu01 m) (isHomog_sub (hz_prop 1 m).1 (hz_prop 0 m).1))
          (isHomog_smul _ (hdeg_z ▸ isHomog_cross3 (fun t => (ha 0 t).1) (fun t => (ha 1 t).1) m)))
    · exact onOpen2_dot3 (fun m => onOpen1_to_onOpen2_left (ha 0 m).2) (fun m =>
        onOpen2_add (onOpen2_sub (ou01 m) (onOpen2_sub (onOpen1_to_onOpen2_right (hz_prop 1 m).2)
          (onOpen1_to_onOpen2_left (hz_prop 0 m).2)))
          (onOpen2_smul _ (onOpen2_cross3 (fun t => onOpen1_to_onOpen2_left (ha 0 t).2)
            (fun t => onOpen1_to_onOpen2_right (ha 1 t).2) m)))
    · have hsum_k : ∀ k, (h - (-lam) • ω) * gradVec F k = (r12 - r02 + r01) * gradVec F k := by
        intro k
        have hc := cramer_vec (a 1) (a 2) (a 0) (gradVec F) k
        rw [ha_dot 0, ha_dot 1, ha_dot 2, one_mul, one_mul, one_mul,
          cross3_antisymm (a 0) (a 2) k, dot3_symm (cross3 (a 1) (a 2)) (a 0)] at hc
        have h12 := hD12_eq k
        have h02 := hD02_eq k
        have h01 := hD01_eq k
        have hu := hu_eq k
        dsimp [D12, D02, D01] at h12 h02 h01
        change (h - (-lam) • ω) * gradVec F k = _
        rw [neg_smul, sub_neg_eq_add, add_mul, smul_mul_assoc]
        have hsmul : lam • (ω * gradVec F k) =
            lam • cross3 (a 1) (a 2) k - lam • cross3 (a 0) (a 2) k +
            lam • cross3 (a 0) (a 1) k := by
          have : ω * gradVec F k =
              cross3 (a 1) (a 2) k - cross3 (a 0) (a 2) k + cross3 (a 0) (a 1) k := by
            linear_combination hc
          rw [this, smul_add, smul_sub]
        rw [hsmul]
        linear_combination hu + h12 - h02 + h01
      have hdot := ha_dot 0
      unfold dot3 at hdot
      calc h - (-lam) • ω
          = (h - (-lam) • ω) *
              (a 0 0 * gradVec F 0 + a 0 1 * gradVec F 1 + a 0 2 * gradVec F 2) := by
            rw [hdot, mul_one]
        _ = a 0 0 * ((h - (-lam) • ω) * gradVec F 0) +
            a 0 1 * ((h - (-lam) • ω) * gradVec F 1) +
            a 0 2 * ((h - (-lam) • ω) * gradVec F 2) := by ring
        _ = a 0 0 * ((r12 - r02 + r01) * gradVec F 0) +
            a 0 1 * ((r12 - r02 + r01) * gradVec F 1) +
            a 0 2 * ((r12 - r02 + r01) * gradVec F 2) := by rw [hsum_k 0, hsum_k 1, hsum_k 2]
        _ = (r12 - r02 + r01) *
              (a 0 0 * gradVec F 0 + a 0 1 * gradVec F 1 + a 0 2 * gradVec F 2) := by ring
        _ = r12 - r02 + r01 := by rw [hdot, mul_one]
  · rintro ⟨lam, hcob⟩ k
    have hmul := isCech2Coboundary_mul_poly (pderiv_isHomogeneous hF.2.1 k) hcob
    have hn1 : 1 ≤ n := by have := hF.1; omega
    have hdeg : ((n - 1 : ℕ) : ℤ) + (3 - 3 * (n : ℤ)) = 2 - 2 * (n : ℤ) := by omega
    rw [hdeg] at hmul
    have hωk := isCech2Coboundary_smul lam (omega_annihilated ha ha_dot k)
    have hsum := isCech2Coboundary_add hmul hωk
    have heq : polyToLaurent (MvPolynomial.pderiv k F) * (h - lam • ω) +
        lam • (gradVec F k * ω) = gradVec F k * h := by
      change gradVec F k * (h - lam • ω) + lam • (gradVec F k * ω) = gradVec F k * h
      rw [mul_sub, mul_smul_comm, sub_add_cancel]
    rwa [heq] at hsum

/-! ### Part 6: Serre duality, dualCurvePoly, and diffOp apolarity -/

private noncomputable def fin3Exp (a0 a1 a2 : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a0, a1, a2]

private lemma fin3Exp_apply (a0 a1 a2 : ℕ) :
    fin3Exp a0 a1 a2 0 = a0 ∧ fin3Exp a0 a1 a2 1 = a1 ∧ fin3Exp a0 a1 a2 2 = a2 := by
  simp [fin3Exp]

private lemma X_pow_triple_eq_monomial (a0 a1 a2 : ℕ) :
    (MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ a1 * MvPolynomial.X 2 ^ a2 : Poly3) =
      MvPolynomial.monomial (fin3Exp a0 a1 a2) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [fin3Exp]

private lemma mem_degTriples_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ degTriples k ↔ p.1 + p.2 ≤ k := by
  unfold degTriples
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

private lemma coeff_dualCurvePoly {n : ℕ} (h : Laurent3) (d : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff d (dualCurvePoly n h) =
      if d 0 + d 1 + d 2 = 3 * n - 6 then
        (((3 * n - 6).factorial : ℂ) /
          (((d 0).factorial : ℂ) * ((d 1).factorial : ℂ) * ((d 2).factorial : ℂ))) *
          h.coeff ![-1 - (d 0 : ℤ), -1 - (d 1 : ℤ), -1 - (d 2 : ℤ)]
      else 0 := by
  unfold dualCurvePoly
  set k := 3 * n - 6
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ p ∈ degTriples k,
      MvPolynomial.coeff d
        (MvPolynomial.C (((k.factorial : ℂ) /
          (((p.1).factorial : ℂ) * ((p.2).factorial : ℂ) * ((k - p.1 - p.2).factorial : ℂ))) *
          h.coeff ![-1 - (p.1 : ℤ), -1 - (p.2 : ℤ), -1 - ((k - p.1 - p.2 : ℕ) : ℤ)]) *
        (MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2 *
          MvPolynomial.X 2 ^ (k - p.1 - p.2))) =
      if p = (d 0, d 1) ∧ d 0 + d 1 + d 2 = k then
        ((k.factorial : ℂ) /
          (((d 0).factorial : ℂ) * ((d 1).factorial : ℂ) * ((d 2).factorial : ℂ))) *
          h.coeff ![-1 - (d 0 : ℤ), -1 - (d 1 : ℤ), -1 - (d 2 : ℤ)]
      else 0 := by
    intro p hp
    have hp_le : p.1 + p.2 ≤ k := mem_degTriples_iff.mp hp
    rw [X_pow_triple_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    by_cases heq : fin3Exp p.1 p.2 (k - p.1 - p.2) = d
    · have h0 : p.1 = d 0 := by rw [← heq]; exact (fin3Exp_apply p.1 p.2 (k - p.1 - p.2)).1
      have h1 : p.2 = d 1 := by rw [← heq]; exact (fin3Exp_apply p.1 p.2 (k - p.1 - p.2)).2.1
      have h2 : k - p.1 - p.2 = d 2 := by
        rw [← heq]; exact (fin3Exp_apply p.1 p.2 (k - p.1 - p.2)).2.2
      have hsum : d 0 + d 1 + d 2 = k := by omega
      have hp_eq : p = (d 0, d 1) := Prod.ext h0 h1
      rw [if_pos heq, if_pos ⟨hp_eq, hsum⟩]
      rw [h2, h0, h1]
    · rw [if_neg heq, if_neg]
      rintro ⟨hp_eq, hsum⟩
      apply heq
      ext i
      have h0 : p.1 = d 0 := congr_arg Prod.fst hp_eq
      have h1 : p.2 = d 1 := congr_arg Prod.snd hp_eq
      have h2 : k - p.1 - p.2 = d 2 := by omega
      fin_cases i
      · simpa [fin3Exp] using h0
      · simpa [fin3Exp] using h1
      · simpa [fin3Exp] using h2
  dsimp only
  rw [Finset.sum_congr rfl hterm]
  by_cases hsum : d 0 + d 1 + d 2 = k
  · rw [if_pos hsum]
    have hmem : (d 0, d 1) ∈ degTriples k := mem_degTriples_iff.mpr (by omega)
    rw [Finset.sum_eq_single (d 0, d 1)]
    · rw [if_pos ⟨rfl, hsum⟩]
    · intro p _ hne; rw [if_neg (fun h => hne h.1)]
    · intro hnot; exact (hnot hmem).elim
  · rw [if_neg hsum]
    exact Finset.sum_eq_zero fun p _ => if_neg (fun h => hsum h.2)

private lemma dualCurvePoly_isHomogeneous (n : ℕ) (h : Laurent3) :
    (dualCurvePoly n h).IsHomogeneous (3 * n - 6) := by
  intro d hd
  rw [coeff_dualCurvePoly] at hd
  by_cases hsum : d 0 + d 1 + d 2 = 3 * n - 6
  · rw [weight_one_eq]; exact hsum
  · exact (hd (if_neg hsum)).elim

private lemma dualCurvePoly_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) {h : Laurent3}
    (hh : IsHomog (3 - 3 * (n : ℤ)) h) :
    dualCurvePoly n h = 0 ↔ IsCech2Coboundary (3 - 3 * (n : ℤ)) h := by
  rw [isCech2Coboundary_iff hh]
  constructor
  · intro h0 e he
    by_cases hsum : e 0 + e 1 + e 2 = 3 - 3 * (n : ℤ)
    · let a0 : ℕ := (-1 - e 0).toNat
      let a1 : ℕ := (-1 - e 1).toNat
      let a2 : ℕ := (-1 - e 2).toNat
      have ha0 : (a0 : ℤ) = -1 - e 0 := Int.toNat_of_nonneg (by linarith [he 0])
      have ha1 : (a1 : ℤ) = -1 - e 1 := Int.toNat_of_nonneg (by linarith [he 1])
      have ha2 : (a2 : ℤ) = -1 - e 2 := Int.toNat_of_nonneg (by linarith [he 2])
      have hdeg : a0 + a1 + a2 = 3 * n - 6 := by omega
      have hc := congr_arg (MvPolynomial.coeff (fin3Exp a0 a1 a2)) h0
      rw [coeff_dualCurvePoly, MvPolynomial.coeff_zero] at hc
      have hf := fin3Exp_apply a0 a1 a2
      rw [hf.1, hf.2.1, hf.2.2, if_pos hdeg] at hc
      have he_eq : ![-1 - (a0 : ℤ), -1 - (a1 : ℤ), -1 - (a2 : ℤ)] = e := by
        ext i; fin_cases i <;> simp <;> linarith
      rw [he_eq] at hc
      have hfac_ne : (((3 * n - 6).factorial : ℂ) /
          ((a0.factorial : ℂ) * (a1.factorial : ℂ) * (a2.factorial : ℂ))) ≠ 0 := by
        refine div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact (mul_eq_zero.mp hc).resolve_left hfac_ne
    · by_contra hne; exact hsum (hh e hne)
  · intro hall
    ext d
    rw [coeff_dualCurvePoly, MvPolynomial.coeff_zero]
    split_ifs with hsum
    · rw [hall _ (fun k => by fin_cases k <;> simp <;> omega), mul_zero]
    · rfl

private lemma dualCurvePoly_sub (n : ℕ) (h₁ h₂ : Laurent3) :
    dualCurvePoly n (h₁ - h₂) = dualCurvePoly n h₁ - dualCurvePoly n h₂ := by
  ext d
  rw [MvPolynomial.coeff_sub, coeff_dualCurvePoly, coeff_dualCurvePoly, coeff_dualCurvePoly]
  split_ifs
  · simp [AddMonoidAlgebra.coeff_sub, mul_sub]
  · ring

private lemma dualCurvePoly_smul (n : ℕ) (c : ℂ) (h : Laurent3) :
    dualCurvePoly n (c • h) = MvPolynomial.C c * dualCurvePoly n h := by
  ext d
  rw [MvPolynomial.coeff_C_mul, coeff_dualCurvePoly, coeff_dualCurvePoly]
  split_ifs
  · simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; ring
  · ring

private lemma dualCurvePoly_surj {n : ℕ} (hn : 3 ≤ n) {Ψ : Poly3}
    (hΨ : Ψ.IsHomogeneous (3 * n - 6)) :
    ∃ h : Laurent3, IsHomog (3 - 3 * (n : ℤ)) h ∧ dualCurvePoly n h = Ψ := by
  set k := 3 * n - 6
  let h : Laurent3 := ∑ p ∈ degTriples k,
    let a0 := p.1
    let a1 := p.2
    let a2 := k - p.1 - p.2
    AddMonoidAlgebra.single ![-1 - (a0 : ℤ), -1 - (a1 : ℤ), -1 - (a2 : ℤ)]
      ((((a0.factorial : ℂ) * (a1.factorial : ℂ) * (a2.factorial : ℂ)) / (k.factorial : ℂ)) *
        MvPolynomial.coeff (fin3Exp a0 a1 a2) Ψ)
  have hcoeff_sum : ∀ e : Fin 3 → ℤ, h.coeff e =
      ∑ p ∈ degTriples k,
        if ![-1 - (p.1 : ℤ), -1 - (p.2 : ℤ), -1 - ((k - p.1 - p.2 : ℕ) : ℤ)] = e then
          ((((p.1).factorial : ℂ) * ((p.2).factorial : ℂ) * ((k - p.1 - p.2).factorial : ℂ)) /
            (k.factorial : ℂ)) * MvPolynomial.coeff (fin3Exp p.1 p.2 (k - p.1 - p.2)) Ψ
        else 0 := fun e => by
    dsimp [h]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine ⟨h, ?_, ?_⟩
  · intro e he
    rw [hcoeff_sum] at he
    by_contra hdeg
    apply he
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [if_neg]
    intro heq
    have hp_le : p.1 + p.2 ≤ k := mem_degTriples_iff.mp hp
    have hk_eq : (k : ℤ) = 3 * (n : ℤ) - 6 := by omega
    apply hdeg
    rw [← heq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    omega
  · ext d
    rw [coeff_dualCurvePoly]
    by_cases hsum : d 0 + d 1 + d 2 = k
    · rw [if_pos hsum, hcoeff_sum]
      have hmem : (d 0, d 1) ∈ degTriples k := mem_degTriples_iff.mpr (by omega)
      rw [Finset.sum_eq_single (d 0, d 1)]
      · have hd2 : k - d 0 - d 1 = d 2 := by omega
        have hexp : ![-1 - ((d 0) : ℤ), -1 - ((d 1) : ℤ), -1 - ((k - d 0 - d 1 : ℕ) : ℤ)] =
            ![-1 - ((d 0) : ℤ), -1 - ((d 1) : ℤ), -1 - ((d 2) : ℤ)] := by rw [hd2]
        rw [if_pos hexp, hd2]
        have hfin : fin3Exp (d 0) (d 1) (d 2) = d := by
          ext i; fin_cases i <;> simp [fin3Exp]
        rw [hfin]
        have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h0_ne : ((d 0).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1_ne : ((d 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2_ne : ((d 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        change ((k.factorial : ℂ) /
          (((d 0).factorial : ℂ) * ((d 1).factorial : ℂ) * ((d 2).factorial : ℂ))) *
          ((((d 0).factorial : ℂ) * ((d 1).factorial : ℂ) * ((d 2).factorial : ℂ)) /
            (k.factorial : ℂ) * MvPolynomial.coeff d Ψ) = MvPolynomial.coeff d Ψ
        field_simp [hk_ne, h0_ne, h1_ne, h2_ne]
      · intro p _ hne
        rw [if_neg]
        intro heq
        apply hne
        have e0 := congr_fun heq 0
        have e1 := congr_fun heq 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
        exact Prod.ext (by omega) (by omega)
      · intro hnot; exact (hnot hmem).elim
    · rw [if_neg hsum]
      symm
      by_contra hne
      exact hsum (isHomog_poly_coeff_sum hΨ hne)

private lemma pderiv_pow_monomial (i : Fin 3) (b : ℕ) (d : Fin 3 →₀ ℕ) (c : ℂ) :
    ((MvPolynomial.pderiv i).toLinearMap ^ b) (MvPolynomial.monomial d c) =
      if b ≤ d i then
        MvPolynomial.monomial (d - Finsupp.single i b)
          (c * (((d i).factorial : ℂ) / (((d i - b).factorial : ℂ))))
      else 0 := by
  induction b generalizing d c with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ b ih =>
    rw [pow_succ, Module.End.mul_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_monomial, ih]
    by_cases hb1 : b + 1 ≤ d i
    · have hb_le : b ≤ (d - Finsupp.single i (1 : ℕ)) i := by
        simp [Finsupp.tsub_apply]; omega
      rw [if_pos hb_le, if_pos hb1]
      have hsub : d - Finsupp.single i (1 : ℕ) - Finsupp.single i b =
          d - Finsupp.single i (b + 1) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [Finsupp.tsub_apply]; omega
        · simp [Finsupp.tsub_apply, hj]
      rw [hsub]
      congr 1
      have hsub_i : (d - Finsupp.single i (1 : ℕ)) i = d i - 1 := by
        simp [Finsupp.tsub_apply]
      rw [hsub_i, show d i - 1 - b = d i - (b + 1) by omega]
      have hfac : ((d i).factorial : ℂ) = (d i : ℂ) * (((d i - 1).factorial : ℂ)) := by
        have hdi : d i = (d i - 1) + 1 := by omega
        have hcast : (d i : ℂ) = ((d i - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast hdi
        conv_lhs => rw [hdi, Nat.factorial_succ]
        rw [hcast]
        push_cast
        ring
      have hne : (((d i - (b + 1)).factorial : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]; field_simp [hne]
    · rw [if_neg hb1]
      by_cases hdi0 : d i = 0
      · simp [hdi0]
      · have hnb : ¬ b ≤ (d - Finsupp.single i (1 : ℕ)) i := by
          simp [Finsupp.tsub_apply]; omega
        rw [if_neg hnb]

private lemma pderiv_triple_monomial (b d : Fin 3 →₀ ℕ) (c : ℂ) :
    ((MvPolynomial.pderiv (0 : Fin 3)).toLinearMap ^ b 0)
      (((MvPolynomial.pderiv (1 : Fin 3)).toLinearMap ^ b 1)
        (((MvPolynomial.pderiv (2 : Fin 3)).toLinearMap ^ b 2)
          (MvPolynomial.monomial d c))) =
    if b ≤ d then
      MvPolynomial.monomial (d - b)
        (c * ((((d 0).factorial : ℂ) / (((d 0 - b 0).factorial : ℂ))) *
              (((d 1).factorial : ℂ) / (((d 1 - b 1).factorial : ℂ))) *
              (((d 2).factorial : ℂ) / (((d 2 - b 2).factorial : ℂ)))))
    else 0 := by
  rw [pderiv_pow_monomial]
  by_cases h2 : b 2 ≤ d 2
  · rw [if_pos h2, pderiv_pow_monomial]
    have h1_eq : (d - Finsupp.single (2 : Fin 3) (b 2)) 1 = d 1 := by
      simp [Finsupp.tsub_apply]
    rw [h1_eq]
    by_cases h1 : b 1 ≤ d 1
    · rw [if_pos h1, pderiv_pow_monomial]
      have h0_eq : (d - Finsupp.single (2 : Fin 3) (b 2) - Finsupp.single (1 : Fin 3) (b 1)) 0 =
          d 0 := by
        simp [Finsupp.tsub_apply]
      rw [h0_eq]
      by_cases h0 : b 0 ≤ d 0
      · have hle : b ≤ d := fun i => by fin_cases i <;> assumption
        rw [if_pos h0, if_pos hle]
        have hsub : d - Finsupp.single (2 : Fin 3) (b 2) - Finsupp.single (1 : Fin 3) (b 1) -
            Finsupp.single (0 : Fin 3) (b 0) = d - b := by
          ext i; fin_cases i <;> simp [Finsupp.tsub_apply]
        rw [hsub]; congr 1; ring
      · have hnle : ¬ b ≤ d := fun h => h0 (h 0)
        rw [if_neg h0, if_neg hnle]
    · have hnle : ¬ b ≤ d := fun h => h1 (h 1)
      rw [if_neg h1, LinearMap.map_zero, if_neg hnle]
  · have hnle : ¬ b ≤ d := fun h => h2 (h 2)
    rw [if_neg h2, LinearMap.map_zero, LinearMap.map_zero, if_neg hnle]

private lemma coeff_diffOp_dualCurvePoly {n m : ℕ} {P : Poly3} {h : Laurent3}
    (hP : P.IsHomogeneous m) (hm : m ≤ 3 * n - 6) (c : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff c (diffOp P (dualCurvePoly n h)) =
      if c 0 + c 1 + c 2 = 3 * n - 6 - m then
        (((3 * n - 6).factorial : ℂ) /
          (((c 0).factorial : ℂ) * ((c 1).factorial : ℂ) * ((c 2).factorial : ℂ))) *
          (polyToLaurent P * h).coeff ![-1 - (c 0 : ℤ), -1 - (c 1 : ℤ), -1 - (c 2 : ℤ)]
      else 0 := by
  unfold diffOp
  rw [MvPolynomial.coeff_sum]
  set k := 3 * n - 6
  have hQ_sum : dualCurvePoly n h = ∑ d ∈ (dualCurvePoly n h).support,
      MvPolynomial.monomial d (MvPolynomial.coeff d (dualCurvePoly n h)) :=
    (dualCurvePoly n h).as_sum
  have hterm : ∀ b ∈ P.support,
      MvPolynomial.coeff c (MvPolynomial.coeff b P •
        ((MvPolynomial.pderiv (0 : Fin 3)).toLinearMap ^ b 0)
          (((MvPolynomial.pderiv (1 : Fin 3)).toLinearMap ^ b 1)
            (((MvPolynomial.pderiv (2 : Fin 3)).toLinearMap ^ b 2) (dualCurvePoly n h)))) =
      if c 0 + c 1 + c 2 = k - m then
        ((k.factorial : ℂ) /
          (((c 0).factorial : ℂ) * ((c 1).factorial : ℂ) * ((c 2).factorial : ℂ))) *
        (MvPolynomial.coeff b P *
          h.coeff (![-1 - (c 0 : ℤ), -1 - (c 1 : ℤ), -1 - (c 2 : ℤ)] - expToZ b))
      else 0 := by
    intro b hb
    have hb_deg : b 0 + b 1 + b 2 = m := isHomog_poly_coeff_sum hP (Finsupp.mem_support_iff.mp hb)
    rw [hQ_sum, map_sum, map_sum, map_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
    have hinner : ∀ d ∈ (dualCurvePoly n h).support,
        MvPolynomial.coeff c
          (((MvPolynomial.pderiv (0 : Fin 3)).toLinearMap ^ b 0)
            (((MvPolynomial.pderiv (1 : Fin 3)).toLinearMap ^ b 1)
              (((MvPolynomial.pderiv (2 : Fin 3)).toLinearMap ^ b 2)
                (MvPolynomial.monomial d (MvPolynomial.coeff d (dualCurvePoly n h)))))) =
        if d = b + c then
          ((k.factorial : ℂ) /
            (((c 0).factorial : ℂ) * ((c 1).factorial : ℂ) * ((c 2).factorial : ℂ))) *
          h.coeff (![-1 - (c 0 : ℤ), -1 - (c 1 : ℤ), -1 - (c 2 : ℤ)] - expToZ b)
        else 0 := by
      intro d hd
      rw [pderiv_triple_monomial]
      by_cases hle : b ≤ d
      · rw [if_pos hle, MvPolynomial.coeff_monomial]
        by_cases hsub : d - b = c
        · have hd_eq : d = b + c := by
            ext i; have hi := DFunLike.congr_fun hsub i
            simp only [Finsupp.tsub_apply, Finsupp.add_apply] at hi ⊢
            have := hle i; omega
          rw [if_pos hsub, if_pos hd_eq]
          have hd_sum : d 0 + d 1 + d 2 = k :=
            isHomog_poly_coeff_sum (dualCurvePoly_isHomogeneous n h) (Finsupp.mem_support_iff.mp hd)
          rw [coeff_dualCurvePoly, if_pos hd_sum]
          have h0 : d 0 - b 0 = c 0 := by
            have := DFunLike.congr_fun hsub 0; simpa using this
          have h1 : d 1 - b 1 = c 1 := by
            have := DFunLike.congr_fun hsub 1; simpa using this
          have h2 : d 2 - b 2 = c 2 := by
            have := DFunLike.congr_fun hsub 2; simpa using this
          rw [h0, h1, h2]
          have hexp : ![-1 - (d 0 : ℤ), -1 - (d 1 : ℤ), -1 - (d 2 : ℤ)] =
              ![-1 - (c 0 : ℤ), -1 - (c 1 : ℤ), -1 - (c 2 : ℤ)] - expToZ b := by
            ext i; fin_cases i <;> simp [hd_eq, expToZ] <;> ring
          rw [hexp]
          have hd0 : ((d 0).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hd1 : ((d 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hd2 : ((d 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hc0 : ((c 0).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hc1 : ((c 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hc2 : ((c 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hk_eq : (3 * n - 6 : ℕ) = k := rfl
          rw [hk_eq]
          field_simp [hd0, hd1, hd2, hc0, hc1, hc2]
        · rw [if_neg hsub, if_neg]
          intro hd_eq; apply hsub; rw [hd_eq]; ext i; simp
      · rw [if_neg hle, MvPolynomial.coeff_zero, if_neg]
        intro hd_eq; apply hle; rw [hd_eq]; intro i; simp
    rw [Finset.sum_congr rfl hinner]
    by_cases hcsum : c 0 + c 1 + c 2 = k - m
    · rw [if_pos hcsum]
      by_cases hmem : b + c ∈ (dualCurvePoly n h).support
      · rw [Finset.sum_eq_single (b + c), if_pos rfl, smul_eq_mul]
        · ring
        · intro d _ hne; rw [if_neg hne]
        · intro hn'; exact (hn' hmem).elim
      · have hsum0 : ∑ d ∈ (dualCurvePoly n h).support,
            (if d = b + c then
              ((k.factorial : ℂ) /
                (((c 0).factorial : ℂ) * ((c 1).factorial : ℂ) * ((c 2).factorial : ℂ))) *
              h.coeff (![-1 - (c 0 : ℤ), -1 - (c 1 : ℤ), -1 - (c 2 : ℤ)] - expToZ b)
            else 0) = 0 :=
          Finset.sum_eq_zero fun d hd => if_neg (fun (heq : d = b + c) => hmem (heq ▸ hd))
        rw [hsum0, smul_zero]
        have hzero : MvPolynomial.coeff (b + c) (dualCurvePoly n h) = 0 :=
          Finsupp.notMem_support_iff.mp hmem
        have hbc_sum : (b + c) 0 + (b + c) 1 + (b + c) 2 = k := by
          simp only [Finsupp.add_apply]; omega
        rw [coeff_dualCurvePoly, if_pos hbc_sum] at hzero
        have hfac_ne : ((k.factorial : ℂ) /
            ((((b + c) 0).factorial : ℂ) * (((b + c) 1).factorial : ℂ) *
              (((b + c) 2).factorial : ℂ))) ≠ 0 := by
          refine div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
          refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
            exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hh0 := (mul_eq_zero.mp hzero).resolve_left hfac_ne
        have hexp : ![-1 - (c 0 : ℤ), -1 - (c 1 : ℤ), -1 - (c 2 : ℤ)] - expToZ b =
            ![-1 - ((b + c) 0 : ℤ), -1 - ((b + c) 1 : ℤ), -1 - ((b + c) 2 : ℤ)] := by
          ext i; fin_cases i <;> simp [expToZ] <;> ring
        rw [hexp, hh0, mul_zero, mul_zero]
    · rw [if_neg hcsum]
      have hnot : b + c ∉ (dualCurvePoly n h).support := by
        intro hmem
        have hdeg := isHomog_poly_coeff_sum (dualCurvePoly_isHomogeneous n h)
          (Finsupp.mem_support_iff.mp hmem)
        simp only [Finsupp.add_apply] at hdeg
        exact hcsum (by omega)
      have hsum0 : ∑ d ∈ (dualCurvePoly n h).support,
          (if d = b + c then
            ((k.factorial : ℂ) /
              (((c 0).factorial : ℂ) * ((c 1).factorial : ℂ) * ((c 2).factorial : ℂ))) *
            h.coeff (![-1 - (c 0 : ℤ), -1 - (c 1 : ℤ), -1 - (c 2 : ℤ)] - expToZ b)
          else 0) = 0 :=
        Finset.sum_eq_zero fun d hd => if_neg (fun (heq : d = b + c) => hnot (heq ▸ hd))
      rw [hsum0, smul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcsum : c 0 + c 1 + c 2 = k - m
  · simp_rw [if_pos hcsum]
    rw [← Finset.mul_sum]
    congr 1
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    have hsupp_eq : (polyToLaurent P).coeff.support = P.support.image expToZ := by
      ext e
      simp only [Finsupp.mem_support_iff, Finset.mem_image, MvPolynomial.mem_support_iff]
      rw [polyToLaurent_coeff]
      constructor
      · intro he
        split_ifs at he with hnn
        · refine ⟨Finsupp.equivFunOnFinite.symm fun i => (e i).toNat, he, ?_⟩
          ext i; simp [expToZ, Int.toNat_of_nonneg (hnn i)]
        · exact (he rfl).elim
      · rintro ⟨b, hb, rfl⟩
        have hnn : ∀ i, 0 ≤ expToZ b i := fun i => Int.natCast_nonneg (b i)
        rw [if_pos hnn]
        have hsym : (Finsupp.equivFunOnFinite.symm fun i => (expToZ b i).toNat) = b := by
          ext i; simp [expToZ]
        rwa [hsym]
    rw [hsupp_eq, Finset.sum_image (fun x _ y _ hxy => expToZ_injective hxy)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hnn : ∀ i, 0 ≤ expToZ b i := fun i => Int.natCast_nonneg (b i)
    rw [polyToLaurent_coeff, if_pos hnn]
    have hsym : (Finsupp.equivFunOnFinite.symm fun i => (expToZ b i).toNat) = b := by
      ext i; simp [expToZ]
    rw [hsym, sub_eq_neg_add]
  · simp_rw [if_neg hcsum, Finset.sum_const_zero]

private lemma diffOp_dualCurvePoly_eq_zero_iff {n m : ℕ} (_hn : 3 ≤ n) {P : Poly3} {h : Laurent3}
    (hP : P.IsHomogeneous m) (hm : m ≤ 3 * n - 6) (hh : IsHomog (3 - 3 * (n : ℤ)) h) :
    diffOp P (dualCurvePoly n h) = 0 ↔
      IsCech2Coboundary ((m : ℤ) + (3 - 3 * (n : ℤ))) (polyToLaurent P * h) := by
  have hPh : IsHomog ((m : ℤ) + (3 - 3 * (n : ℤ))) (polyToLaurent P * h) :=
    isHomog_mul (polyToLaurent_isHomog hP) hh
  rw [isCech2Coboundary_iff hPh]
  constructor
  · intro h0 e he
    by_cases hsum : e 0 + e 1 + e 2 = (m : ℤ) + (3 - 3 * (n : ℤ))
    · let c0 : ℕ := (-1 - e 0).toNat
      let c1 : ℕ := (-1 - e 1).toNat
      let c2 : ℕ := (-1 - e 2).toNat
      have hc0 : (c0 : ℤ) = -1 - e 0 := Int.toNat_of_nonneg (by linarith [he 0])
      have hc1 : (c1 : ℤ) = -1 - e 1 := Int.toNat_of_nonneg (by linarith [he 1])
      have hc2 : (c2 : ℤ) = -1 - e 2 := Int.toNat_of_nonneg (by linarith [he 2])
      have hdeg : c0 + c1 + c2 = 3 * n - 6 - m := by omega
      have hc := congr_arg (MvPolynomial.coeff (fin3Exp c0 c1 c2)) h0
      rw [coeff_diffOp_dualCurvePoly hP hm, MvPolynomial.coeff_zero] at hc
      have hf := fin3Exp_apply c0 c1 c2
      rw [hf.1, hf.2.1, hf.2.2, if_pos hdeg] at hc
      have he_eq : ![-1 - (c0 : ℤ), -1 - (c1 : ℤ), -1 - (c2 : ℤ)] = e := by
        ext i; fin_cases i <;> simp <;> linarith
      rw [he_eq] at hc
      have hfac_ne : (((3 * n - 6).factorial : ℂ) /
          ((c0.factorial : ℂ) * (c1.factorial : ℂ) * (c2.factorial : ℂ))) ≠ 0 := by
        refine div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact (mul_eq_zero.mp hc).resolve_left hfac_ne
    · by_contra hne; exact hsum (hPh e hne)
  · intro hall
    ext c
    rw [coeff_diffOp_dualCurvePoly hP hm, MvPolynomial.coeff_zero]
    split_ifs with hsum
    · rw [hall _ (fun k => by fin_cases k <;> simp <;> omega), mul_zero]
    · rfl

private lemma eval_dualCurvePoly_eq_serrePairing {n : ℕ} (h : Laurent3) (u : Fin 3 → ℂ) :
    MvPolynomial.eval u (dualCurvePoly n h) =
      serrePairing h
        ((u 0 • MvPolynomial.X 0 + u 1 • MvPolynomial.X 1 + u 2 • MvPolynomial.X 2) ^
          (3 * n - 6)) := by
  set k := 3 * n - 6
  let L : Poly3 := u 0 • MvPolynomial.X 0 + u 1 • MvPolynomial.X 1 + u 2 • MvPolynomial.X 2
  have hL_pow : L ^ k = ∑ p ∈ degTriples k,
      MvPolynomial.C (((k.factorial : ℂ) /
        (((p.1).factorial : ℂ) * ((p.2).factorial : ℂ) * ((k - p.1 - p.2).factorial : ℂ))) *
        (u 0 ^ p.1 * u 1 ^ p.2 * u 2 ^ (k - p.1 - p.2))) *
      (MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2 *
        MvPolynomial.X 2 ^ (k - p.1 - p.2)) := by
    have h1 : L ^ k = ∑ a0 ∈ Finset.range (k + 1),
        ((u 0 • MvPolynomial.X 0) ^ a0 *
          (u 1 • MvPolynomial.X 1 + u 2 • MvPolynomial.X 2) ^ (k - a0)) *
          (k.choose a0 : Poly3) := by
      have : L = u 0 • MvPolynomial.X 0 + (u 1 • MvPolynomial.X 1 + u 2 • MvPolynomial.X 2) := by
        dsimp [L]; ring
      rw [this, add_pow]
    rw [h1]
    have hinner : ∀ a0 ∈ Finset.range (k + 1),
        ((u 0 • MvPolynomial.X 0) ^ a0 *
          (u 1 • MvPolynomial.X 1 + u 2 • MvPolynomial.X 2) ^ (k - a0)) * (k.choose a0 : Poly3) =
        ∑ a1 ∈ Finset.range (k - a0 + 1),
          MvPolynomial.C (((k.factorial : ℂ) /
            ((a0.factorial : ℂ) * (a1.factorial : ℂ) * ((k - a0 - a1).factorial : ℂ))) *
            (u 0 ^ a0 * u 1 ^ a1 * u 2 ^ (k - a0 - a1))) *
          (MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ a1 *
            MvPolynomial.X 2 ^ (k - a0 - a1)) := by
      intro a0 ha0
      have ha0_le : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
      rw [add_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 ha1 => ?_
      have ha1_le : a1 ≤ k - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
      have hchoose : ((k.choose a0 : ℂ) * ((k - a0).choose a1 : ℂ)) =
          (k.factorial : ℂ) /
            ((a0.factorial : ℂ) * (a1.factorial : ℂ) * ((k - a0 - a1).factorial : ℂ)) := by
        have hc1 : (k.choose a0 : ℂ) * (a0.factorial : ℂ) * ((k - a0).factorial : ℂ) =
            (k.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha0_le
        have hc2 : ((k - a0).choose a1 : ℂ) * (a1.factorial : ℂ) * ((k - a0 - a1).factorial : ℂ) =
            ((k - a0).factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha1_le
        have h0_ne : (a0.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1_ne : (a1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2_ne : ((k - a0 - a1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h0_ne, h1_ne, h2_ne]
        linear_combination hc1 + (k.choose a0 : ℂ) * (a0.factorial : ℂ) * hc2
      rw [smul_pow, smul_pow, smul_pow, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
        MvPolynomial.smul_eq_C_mul, ← hchoose]
      simp only [map_mul, map_natCast]
      ring
    rw [Finset.sum_congr rfl hinner]
    let term : ℕ → ℕ → Poly3 := fun a0 a1 =>
      MvPolynomial.C (((k.factorial : ℂ) /
        ((a0.factorial : ℂ) * (a1.factorial : ℂ) * ((k - a0 - a1).factorial : ℂ))) *
        (u 0 ^ a0 * u 1 ^ a1 * u 2 ^ (k - a0 - a1))) *
      (MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ a1 * MvPolynomial.X 2 ^ (k - a0 - a1))
    change ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k - a0 + 1), term a0 a1 =
      ∑ p ∈ degTriples k, term p.1 p.2
    rw [Finset.sum_sigma' (Finset.range (k + 1)) (fun a0 => Finset.range (k - a0 + 1)) term]
    refine Finset.sum_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      exact mem_degTriples_iff.mpr (by omega)
    · intro s₁ _ s₂ _ h; cases s₁; cases s₂; simpa using h
    · intro p hp
      have hp_le := mem_degTriples_iff.mp hp
      refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro s _; rfl
  unfold serrePairing dualCurvePoly
  rw [map_sum, hL_pow, map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [X_pow_triple_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, polyToLaurent_monomial,
    AddMonoidAlgebra.coeff_single_mul_apply]
  have hexp : -expToZ (fin3Exp p.1 p.2 (k - p.1 - p.2)) + (fun _ => -1) =
      ![-1 - (p.1 : ℤ), -1 - (p.2 : ℤ), -1 - ((k - p.1 - p.2 : ℕ) : ℤ)] := by
    ext i; fin_cases i <;> simp [expToZ, fin3Exp] <;> ring
  rw [hexp]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  dsimp only [k]
  ring

private lemma serrePairing_eq_zero_iff_mem_jacobian {n : ℕ} {F : Poly3}
    (hF : IsSmoothPlaneCurve n F) {a : Fin 3 → Fin 3 → Laurent3}
    (ha : ∀ i j, IsHomog (1 - (n : ℤ)) (a i j) ∧ OnOpen1 i (a i j))
    (ha_dot : ∀ i, dot3 (a i) (gradVec F) = 1)
    {h : Laurent3} (hh : IsHomog (3 - 3 * (n : ℤ)) h)
    (hnotcob : ¬ IsCech2Coboundary (3 - 3 * (n : ℤ)) h)
    (hker : ∀ k : Fin 3, IsCech2Coboundary (2 - 2 * (n : ℤ)) (gradVec F k * h))
    (g : Poly3) (hg : g.IsHomogeneous (3 * n - 6)) :
    serrePairing h g = 0 ↔ g ∈ jacobianIdeal F := by
  set k := 3 * n - 6
  have h1 : ∀ f : Poly3, f.IsHomogeneous k → f ∈ jacobianIdeal F → serrePairing h f = 0 := by
    intro f hf hmem
    rcases (Ideal.mem_span_range_iff_exists_fun).mp hmem with ⟨B, hB⟩
    have hcomp := congr_arg (MvPolynomial.homogeneousComponent k) hB
    rw [MvPolynomial.homogeneousComponent_eq_self hf, map_sum] at hcomp
    have hn1_le : n - 1 ≤ k := by have := hF.1; omega
    have hsum_eq : f = ∑ i : Fin 3,
        MvPolynomial.homogeneousComponent (k - (n - 1)) (B i) * MvPolynomial.pderiv i F := by
      rw [← hcomp]
      refine Finset.sum_congr rfl fun i _ =>
        homogeneousComponent_mul_homogeneous (pderiv_isHomogeneous hF.2.1 i) hn1_le
    have hcob_f : IsCech2Coboundary (-3) (polyToLaurent f * h) := by
      rw [hsum_eq, map_sum, Finset.sum_mul]
      have hdeg_f : ((k - (n - 1) : ℕ) : ℤ) + (2 - 2 * (n : ℤ)) = -3 := by
        have := hF.1; omega
      have hterm : ∀ i : Fin 3, IsCech2Coboundary (-3)
          (polyToLaurent (MvPolynomial.homogeneousComponent (k - (n - 1)) (B i) *
            MvPolynomial.pderiv i F) * h) := fun i => by
        rw [map_mul, mul_assoc]
        have := isCech2Coboundary_mul_poly
          (MvPolynomial.homogeneousComponent_isHomogeneous (k - (n - 1)) (B i)) (hker i)
        rwa [hdeg_f] at this
      rw [Fin.sum_univ_three]
      exact isCech2Coboundary_add (isCech2Coboundary_add (hterm 0) (hterm 1)) (hterm 2)
    have hhom_f : IsHomog (-3) (polyToLaurent f * h) := by
      have hdeg : (k : ℤ) + (3 - 3 * (n : ℤ)) = -3 := by have := hF.1; omega
      exact hdeg ▸ isHomog_mul (polyToLaurent_isHomog hf) hh
    exact (isCech2Coboundary_iff hhom_f).mp hcob_f (fun _ => -1) (fun _ => by norm_num)
  constructor
  · intro hzero
    by_contra hnotmem
    let Vk := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k
    let W : Submodule ℂ Vk :=
      (jacobianIdeal F).restrictScalars ℂ |>.comap Vk.subtype
    let g_v : Vk := ⟨g, hg⟩
    have hg_notW : g_v ∉ W := hnotmem
    let qg : Vk ⧸ W := Submodule.Quotient.mk g_v
    have hqg_ne : qg ≠ 0 := fun h0 => hg_notW ((Submodule.Quotient.mk_eq_zero W).mp h0)
    let b := Module.Basis.ofVectorSpace ℂ (Vk ⧸ W)
    have hex_coord : ∃ idx, b.repr qg idx ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hqg_ne
      apply b.repr.injective
      ext idx
      simpa using hall idx
    rcases hex_coord with ⟨idx, hidx⟩
    let ψ_quot : (Vk ⧸ W) →ₗ[ℂ] ℂ := b.coord idx
    let ψ : Vk →ₗ[ℂ] ℂ := ψ_quot.comp (Submodule.mkQ W)
    have hψ_g : ψ g_v ≠ 0 := hidx
    have hψ_W : ∀ v ∈ W, ψ v = 0 := fun v hv => by
      dsimp [ψ]
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hv, map_zero]
    let hψ : Laurent3 := ∑ p ∈ degTriples k,
      let a0 := p.1
      let a1 := p.2
      let a2 := k - p.1 - p.2
      AddMonoidAlgebra.single ![-1 - (a0 : ℤ), -1 - (a1 : ℤ), -1 - (a2 : ℤ)]
        (ψ ⟨MvPolynomial.homogeneousComponent k (MvPolynomial.monomial (fin3Exp a0 a1 a2) 1),
          MvPolynomial.homogeneousComponent_isHomogeneous k _⟩)
    have hhψ_coeff : ∀ e : Fin 3 → ℤ, hψ.coeff e =
        ∑ p ∈ degTriples k,
          if ![-1 - (p.1 : ℤ), -1 - (p.2 : ℤ), -1 - ((k - p.1 - p.2 : ℕ) : ℤ)] = e then
            ψ ⟨MvPolynomial.homogeneousComponent k
              (MvPolynomial.monomial (fin3Exp p.1 p.2 (k - p.1 - p.2)) 1),
              MvPolynomial.homogeneousComponent_isHomogeneous k _⟩
          else 0 := fun e => by
      dsimp [hψ]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hhψ_hom : IsHomog (3 - 3 * (n : ℤ)) hψ := by
      intro e he
      rw [hhψ_coeff] at he
      by_contra hdeg
      apply he
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [if_neg]
      intro heq
      have hp_le := mem_degTriples_iff.mp hp
      have := hF.1
      apply hdeg
      rw [← heq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      omega
    have hserre_eq_ψ : ∀ v : Vk, serrePairing hψ v.1 = ψ v := by
      intro v
      have hdecomp : v = ∑ d ∈ v.1.support,
          MvPolynomial.coeff d v.1 •
            (⟨MvPolynomial.homogeneousComponent k (MvPolynomial.monomial d 1),
              MvPolynomial.homogeneousComponent_isHomogeneous k _⟩ : Vk) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul]
        conv_lhs => rw [v.1.as_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_sum : d 0 + d 1 + d 2 = k :=
          isHomog_poly_coeff_sum v.2 (Finsupp.mem_support_iff.mp hd)
        rw [MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_monomial_sum d 1 hd_sum),
          MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      conv_rhs => rw [hdecomp, map_sum]
      conv_lhs => rw [v.1.as_sum]
      unfold serrePairing
      rw [map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_sum : d 0 + d 1 + d 2 = k :=
        isHomog_poly_coeff_sum v.2 (Finsupp.mem_support_iff.mp hd)
      rw [map_smul, polyToLaurent_monomial, AddMonoidAlgebra.coeff_single_mul_apply, hhψ_coeff]
      have hmem : (d 0, d 1) ∈ degTriples k := mem_degTriples_iff.mpr (by omega)
      rw [Finset.sum_eq_single (d 0, d 1)]
      · have hd2 : k - d 0 - d 1 = d 2 := by omega
        have hexp : ![-1 - (d 0 : ℤ), -1 - (d 1 : ℤ), -1 - ((k - d 0 - d 1 : ℕ) : ℤ)] =
            -expToZ d + (fun _ => -1) := by
          rw [hd2]; ext i; fin_cases i <;> simp [expToZ] <;> ring
        have hfin : fin3Exp (d 0) (d 1) (k - d 0 - d 1) = d := by
          rw [hd2]; ext i; fin_cases i <;> simp [fin3Exp]
        rw [if_pos hexp, hfin, smul_eq_mul]
      · intro p _ hne
        rw [if_neg]
        intro heq
        apply hne
        have e0 := congr_fun heq 0
        have e1 := congr_fun heq 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.neg_apply,
          expToZ] at e0 e1
        exact Prod.ext (by omega) (by omega)
      · intro hnot; exact (hnot hmem).elim
    have hhψ_ker : ∀ i : Fin 3, IsCech2Coboundary (2 - 2 * (n : ℤ)) (gradVec F i * hψ) := by
      intro i
      have hhom_i : IsHomog (2 - 2 * (n : ℤ)) (gradVec F i * hψ) := by
        have h1 := isHomog_mul (isHomog_gradVec hF i) hhψ_hom
        have heq : (n : ℤ) - 1 + (3 - 3 * (n : ℤ)) = 2 - 2 * (n : ℤ) := by ring
        rwa [heq] at h1
      rw [isCech2Coboundary_iff hhom_i]
      intro e he
      by_cases hsum : e 0 + e 1 + e 2 = 2 - 2 * (n : ℤ)
      · let c0 : ℕ := (-1 - e 0).toNat
        let c1 : ℕ := (-1 - e 1).toNat
        let c2 : ℕ := (-1 - e 2).toNat
        have hc0 : (c0 : ℤ) = -1 - e 0 := Int.toNat_of_nonneg (by linarith [he 0])
        have hc1 : (c1 : ℤ) = -1 - e 1 := Int.toNat_of_nonneg (by linarith [he 1])
        have hc2 : (c2 : ℤ) = -1 - e 2 := Int.toNat_of_nonneg (by linarith [he 2])
        have hc_sum :
            fin3Exp c0 c1 c2 0 + fin3Exp c0 c1 c2 1 + fin3Exp c0 c1 c2 2 = k - (n - 1) := by
          have := fin3Exp_apply c0 c1 c2
          have := hF.1; omega
        have hprod_hom : (MvPolynomial.monomial (fin3Exp c0 c1 c2) (1 : ℂ) *
            MvPolynomial.pderiv i F).IsHomogeneous k := by
          have := (isHomogeneous_monomial_sum (fin3Exp c0 c1 c2) (1 : ℂ) hc_sum).mul
            (pderiv_isHomogeneous hF.2.1 i)
          have hsub : k - (n - 1) + (n - 1) = k := Nat.sub_add_cancel (by have := hF.1; omega)
          rwa [hsub] at this
        have hprod_W : (⟨MvPolynomial.monomial (fin3Exp c0 c1 c2) 1 * MvPolynomial.pderiv i F,
            hprod_hom⟩ : Vk) ∈ W :=
          show MvPolynomial.monomial (fin3Exp c0 c1 c2) 1 * MvPolynomial.pderiv i F ∈
              jacobianIdeal F from
            Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
        have hserre0 : serrePairing hψ
            (MvPolynomial.monomial (fin3Exp c0 c1 c2) 1 * MvPolynomial.pderiv i F) = 0 := by
          rw [hserre_eq_ψ ⟨_, hprod_hom⟩, hψ_W _ hprod_W]
        unfold serrePairing at hserre0
        rw [map_mul, mul_assoc, polyToLaurent_monomial,
          AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hserre0
        have hexp : -expToZ (fin3Exp c0 c1 c2) + (fun _ => -1) = e := by
          ext m; fin_cases m <;> simp [expToZ, fin3Exp] <;> linarith
        rw [hexp] at hserre0
        exact hserre0
      · by_contra hne; exact hsum (hhom_i e hne)
    obtain ⟨lam₁, hcob₁⟩ := (koszul_cech_kernel_iff hF ha ha_dot hh).mp hker
    obtain ⟨lam₂, hcob₂⟩ := (koszul_cech_kernel_iff hF ha ha_dot hhψ_hom).mp hhψ_ker
    have hlam₁_ne : lam₁ ≠ 0 := by
      rintro rfl
      rw [zero_smul, sub_zero] at hcob₁
      exact hnotcob hcob₁
    let c_ratio : ℂ := lam₂ / lam₁
    have hcob_diff : IsCech2Coboundary (3 - 3 * (n : ℤ)) (hψ - c_ratio • h) := by
      have h1 := isCech2Coboundary_sub hcob₂ (isCech2Coboundary_smul c_ratio hcob₁)
      have heq : (hψ - lam₂ • dot3 (a 0) (cross3 (a 1) (a 2))) -
          c_ratio • (h - lam₁ • dot3 (a 0) (cross3 (a 1) (a 2))) = hψ - c_ratio • h := by
        rw [smul_sub, smul_smul]
        have hcancel : c_ratio * lam₁ = lam₂ := div_mul_cancel₀ lam₂ hlam₁_ne
        rw [hcancel]
        abel
      rwa [heq] at h1
    have hmul_cob : IsCech2Coboundary (-3) (polyToLaurent g * (hψ - c_ratio • h)) := by
      have := isCech2Coboundary_mul_poly hg hcob_diff
      have hdeg : (k : ℤ) + (3 - 3 * (n : ℤ)) = -3 := by have := hF.1; omega
      rwa [hdeg] at this
    have hmul_hom : IsHomog (-3) (polyToLaurent g * (hψ - c_ratio • h)) := by
      have hdeg : (k : ℤ) + (3 - 3 * (n : ℤ)) = -3 := by have := hF.1; omega
      exact hdeg ▸ isHomog_mul (polyToLaurent_isHomog hg) (isHomog_sub hhψ_hom (isHomog_smul _ hh))
    have hpair0 : serrePairing (hψ - c_ratio • h) g = 0 :=
      (isCech2Coboundary_iff hmul_hom).mp hmul_cob (fun _ => -1) (fun _ => by norm_num)
    have hpair_sub : serrePairing (hψ - c_ratio • h) g =
        serrePairing hψ g - c_ratio * serrePairing h g := by
      unfold serrePairing
      rw [mul_sub, mul_smul_comm, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
        Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hpair_sub, hzero, mul_zero, sub_zero] at hpair0
    have hψg0 : ψ g_v = 0 := (hserre_eq_ψ g_v).symm.trans hpair0
    exact hψ_g hψg0
  · exact h1 g hg

theorem main_proof :
    ∀ (n : ℕ) (F : Poly3), IsSmoothPlaneCurve n F →
      (∀ σ12 σ02 σ01 h : Laurent3,
        IsHomog (3 - 2 * (n : ℤ)) σ12 → OnOpen2 1 2 σ12 →
        IsHomog (3 - 2 * (n : ℤ)) σ02 → OnOpen2 0 2 σ02 →
        IsHomog (3 - 2 * (n : ℤ)) σ01 → OnOpen2 0 1 σ01 →
        IsHomog (3 - 3 * (n : ℤ)) h →
        polyToLaurent F * h = σ12 - σ02 + σ01 →
        IsCech2Coboundary (3 - 3 * (n : ℤ)) h →
        ∃ (f : Fin 3 → Laurent3) (q12 q02 q01 : Laurent3),
          (∀ i, IsHomog (3 - 2 * (n : ℤ)) (f i) ∧ OnOpen1 i (f i)) ∧
          IsHomog (3 - 3 * (n : ℤ)) q12 ∧ OnOpen2 1 2 q12 ∧
          IsHomog (3 - 3 * (n : ℤ)) q02 ∧ OnOpen2 0 2 q02 ∧
          IsHomog (3 - 3 * (n : ℤ)) q01 ∧ OnOpen2 0 1 q01 ∧
          σ12 - (f 2 - f 1) = polyToLaurent F * q12 ∧
          σ02 - (f 2 - f 0) = polyToLaurent F * q02 ∧
          σ01 - (f 1 - f 0) = polyToLaurent F * q01) ∧
      (∃ h : Laurent3, IsConormalConnectingClass n F h) ∧
      (∀ h₁ h₂ : Laurent3, IsConormalConnectingClass n F h₁ →
        IsConormalConnectingClass n F h₂ →
          IsCech2Coboundary (3 - 3 * (n : ℤ)) (h₁ - h₂) ∧
          dualCurvePoly n h₁ = dualCurvePoly n h₂) ∧
      (∀ h : Laurent3, IsConormalConnectingClass n F h →
        let Φ := dualCurvePoly n h
        Φ.IsHomogeneous (3 * n - 6) ∧
        Φ ≠ 0 ∧
        ¬ IsCech2Coboundary (3 - 3 * (n : ℤ)) h ∧
        (∀ Ψ : Poly3, Ψ.IsHomogeneous (3 * n - 6) →
          ((∀ i : Fin 3, diffOp (MvPolynomial.pderiv i F) Ψ = 0) ↔
            ∃ lam : ℂ, Ψ = MvPolynomial.C lam * Φ)) ∧
        (∀ g : Poly3, g.IsHomogeneous (3 * n - 6) →
          (serrePairing h g = 0 ↔ g ∈ jacobianIdeal F)) ∧
        (∀ u : Fin 3 → ℂ,
          MvPolynomial.eval u Φ = 0 ↔
            (u 0 • MvPolynomial.X 0 + u 1 • MvPolynomial.X 1 +
              u 2 • MvPolynomial.X 2) ^ (3 * n - 6) ∈ jacobianIdeal F)) := by
  intro n F hF
  obtain ⟨a, ha, ha_dot⟩ := exists_homotopy_vecs hF
  let ω := dot3 (a 0) (cross3 (a 1) (a 2))
  let h₀ := -((n : ℂ) • ω)
  have hh₀ : IsConormalConnectingClass n F h₀ := conormal_class_of_homotopy hF ha ha_dot
  refine ⟨connecting_injective hF, ⟨h₀, hh₀⟩, ?_, ?_⟩
  · intro h₁ h₂ hh₁ hh₂
    have hcob := conormal_class_unique hF hh₁ hh₂
    refine ⟨hcob, ?_⟩
    have hdiff := (dualCurvePoly_eq_zero_iff hF.1 (isHomog_sub hh₁.1 hh₂.1)).mpr hcob
    rw [dualCurvePoly_sub] at hdiff
    exact sub_eq_zero.mp hdiff
  · intro h hh
    have hcob_h₀ : IsCech2Coboundary (3 - 3 * (n : ℤ)) (h - h₀) :=
      conormal_class_unique hF hh hh₀
    have hnotcob : ¬ IsCech2Coboundary (3 - 3 * (n : ℤ)) h := by
      intro hc
      have hc0 := isCech2Coboundary_sub hc hcob_h₀
      have heq : h - (h - h₀) = -((n : ℂ) • ω) := by dsimp [h₀]; abel
      rw [heq] at hc0
      have hneg := isCech2Coboundary_neg hc0
      rw [neg_neg] at hneg
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hF.1; omega)
      have hω_cob := isCech2Coboundary_smul ((n : ℂ)⁻¹) hneg
      rw [smul_smul, inv_mul_cancel₀ hn_ne, one_smul] at hω_cob
      exact omega_not_coboundary hF ha ha_dot hω_cob
    have hker : ∀ i : Fin 3, IsCech2Coboundary (2 - 2 * (n : ℤ)) (gradVec F i * h) := by
      refine (koszul_cech_kernel_iff hF ha ha_dot hh.1).mpr ⟨-(n : ℂ), ?_⟩
      simpa [h₀, neg_smul, sub_neg_eq_add] using hcob_h₀
    have hΦ_ne : dualCurvePoly n h ≠ 0 := fun h0 =>
      hnotcob ((dualCurvePoly_eq_zero_iff hF.1 hh.1).mp h0)
    have hserre := serrePairing_eq_zero_iff_mem_jacobian hF ha ha_dot hh.1 hnotcob hker
    refine ⟨dualCurvePoly_isHomogeneous n h, hΦ_ne, hnotcob, ?_, hserre, ?_⟩
    · intro Ψ hΨ
      obtain ⟨hΨ_L, hhΨ_hom, rfl⟩ := dualCurvePoly_surj hF.1 hΨ
      have hn1_le : n - 1 ≤ 3 * n - 6 := by have := hF.1; omega
      have hdeg_i : ((n - 1 : ℕ) : ℤ) + (3 - 3 * (n : ℤ)) = 2 - 2 * (n : ℤ) := by
        have := hF.1; omega
      have hiff1 : (∀ i : Fin 3, diffOp (MvPolynomial.pderiv i F) (dualCurvePoly n hΨ_L) = 0) ↔
          (∀ i : Fin 3, IsCech2Coboundary (2 - 2 * (n : ℤ)) (gradVec F i * hΨ_L)) := by
        refine forall_congr' fun i => ?_
        rw [diffOp_dualCurvePoly_eq_zero_iff hF.1 (pderiv_isHomogeneous hF.2.1 i) hn1_le hhΨ_hom,
          hdeg_i]
        rfl
      rw [hiff1, koszul_cech_kernel_iff hF ha ha_dot hhΨ_hom]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hF.1; omega)
      constructor
      · rintro ⟨lam, hcob⟩
        refine ⟨-lam / (n : ℂ), ?_⟩
        have hdiff_cob : IsCech2Coboundary (3 - 3 * (n : ℤ)) (hΨ_L - (-lam / (n : ℂ)) • h) := by
          have h1 := isCech2Coboundary_sub hcob
            (isCech2Coboundary_smul (-lam / (n : ℂ)) hcob_h₀)
          have heq : (hΨ_L - lam • ω) - (-lam / (n : ℂ)) • (h - h₀) =
              hΨ_L - (-lam / (n : ℂ)) • h := by
            dsimp [h₀]
            rw [sub_neg_eq_add, smul_add, smul_smul, div_mul_cancel₀ _ hn_ne, neg_smul]
            abel
          rwa [heq] at h1
        have h0 := (dualCurvePoly_eq_zero_iff hF.1
          (isHomog_sub hhΨ_hom (isHomog_smul _ hh.1))).mpr hdiff_cob
        rw [dualCurvePoly_sub, dualCurvePoly_smul] at h0
        exact sub_eq_zero.mp h0
      · rintro ⟨lam, heq⟩
        have h0 : dualCurvePoly n (hΨ_L - lam • h) = 0 := by
          rw [dualCurvePoly_sub, dualCurvePoly_smul, heq, sub_self]
        have hcob := (dualCurvePoly_eq_zero_iff hF.1
          (isHomog_sub hhΨ_hom (isHomog_smul _ hh.1))).mp h0
        refine ⟨-(lam * (n : ℂ)), ?_⟩
        have h1 := isCech2Coboundary_add hcob (isCech2Coboundary_smul lam hcob_h₀)
        have heq2 : (hΨ_L - lam • h) + lam • (h - h₀) = hΨ_L - (-(lam * (n : ℂ))) • ω := by
          dsimp [h₀]
          rw [sub_neg_eq_add, smul_add, smul_smul, neg_smul]
          abel
        rwa [heq2] at h1
    · intro u
      rw [eval_dualCurvePoly_eq_serrePairing]
      have hsmul : ∀ (c : ℂ) (i : Fin 3), (c • (MvPolynomial.X i : Poly3)).IsHomogeneous 1 := by
        intro c i
        rw [MvPolynomial.smul_eq_C_mul]
        simpa using (MvPolynomial.isHomogeneous_C _ c).mul (MvPolynomial.isHomogeneous_X ℂ i)
      have hL_hom : ((u 0 • MvPolynomial.X 0 + u 1 • MvPolynomial.X 1 +
          u 2 • MvPolynomial.X 2 : Poly3) ^ (3 * n - 6)).IsHomogeneous (3 * n - 6) := by
        have h1 : (u 0 • MvPolynomial.X 0 + u 1 • MvPolynomial.X 1 +
            u 2 • MvPolynomial.X 2 : Poly3).IsHomogeneous 1 :=
          ((hsmul (u 0) 0).add (hsmul (u 1) 1)).add (hsmul (u 2) 2)
        simpa using h1.pow (3 * n - 6)
      exact hserre _ hL_hom

end MO217785Proof

theorem OMA.solution : type_of% @OMA.S_mo_217785.main :=
  MO217785Proof.main_proof
