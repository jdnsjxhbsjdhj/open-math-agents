import OMAStatements.S_mo_195233

-- Credit: @pankajarm

namespace OMA.P_mo_195233

open OMA.S_mo_195233
open scoped BigOperators

private theorem fst_pair {k : ℕ} (a b : Roots k) : (jetPair a b).fst = a := rfl

private theorem snd_pair {k : ℕ} (a b : Roots k) : (jetPair a b).snd = b := rfl

private theorem mulPair {k : ℕ} (a b c d : Roots k) :
    jetPair a b * jetPair c d = jetPair (a * c) (a * d + c * b) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change a * d + b * c = a * d + c * b
    rw [mul_comm b c]

private theorem intMulPair {k : ℕ} (z : ℤ) (a b : Roots k) :
    (z : Jet k) * jetPair a b = jetPair ((z : Roots k) * a) ((z : Roots k) * b) := by
  change jetPair (z : Roots k) 0 * jetPair a b = _
  rw [mulPair, mul_zero, add_zero]

private theorem powerPair {k : ℕ} (x b : Roots k) (a : ℕ) :
    jetPair x (x * b) ^ a = jetPair (x ^ a) (x ^ a * ((a : Roots k) * b)) := by
  induction a with
  | zero => apply TrivSqZeroExt.ext <;> simp [fst_pair, snd_pair]
  | succ a ih =>
    rw [pow_succ, ih, mulPair]
    apply TrivSqZeroExt.ext
    · simp [fst_pair, pow_succ]
    · simp only [snd_pair, Nat.cast_succ, pow_succ]
      ring

private theorem jetEntry {k : ℕ} (shape : Fin k → ℕ) (i j : Fin k) :
    jetPair (root j) (-(root j) ^ 2 / 2) ^ rowPower shape i *
        jetPair 1 (-root j) ^ i.val *
        jetPair 1 (((k - 1 : ℕ) : Roots k) * root j / 2) =
      jetPair (root j ^ rowPower shape i)
        (root j ^ rowPower shape i * ((boxWeight shape i : Roots k) * root j)) := by
  have h : i.val ≤ k - 1 := by have := i.isLt; omega
  have h₁ : -(root j) ^ 2 / 2 = root j * (-root j / 2) := by ring
  have h₂ : jetPair 1 (-root j) = jetPair 1 (1 * (-root j)) := by simp
  rw [h₁, h₂, powerPair, powerPair, mulPair, mulPair]
  apply TrivSqZeroExt.ext
  · simp [fst_pair]
  · simp only [snd_pair, one_pow, one_mul, mul_one, rowPower, Nat.cast_add, Nat.cast_sub h,
      boxWeight, Rat.cast_div, Rat.cast_neg, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
    ring

private theorem prodPair {ι : Type*} {k : ℕ} (s : Finset ι) (a b : ι → Roots k) :
    (∏ i ∈ s, jetPair (a i) (a i * b i)) =
      jetPair (∏ i ∈ s, a i) ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply TrivSqZeroExt.ext <;> simp [fst_pair, snd_pair]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, mulPair]
    apply TrivSqZeroExt.ext
    · rfl
    · simp only [snd_pair]
      ring

private theorem prod_addBox {k : ℕ} (shape : Fin k → ℕ) (r : Fin k)
    (σ : Equiv.Perm (Fin k)) :
    (∏ i : Fin k, root (σ i) ^ rowPower (addBox shape r) i) =
      (∏ i : Fin k, root (σ i) ^ rowPower shape i) * root (σ r) := by
  have h (i : Fin k) :
      root (σ i) ^ rowPower (addBox shape r) i =
        root (σ i) ^ rowPower shape i * (if i = r then root (σ i) else 1) := by
    by_cases hi : i = r
    · have he : rowPower (addBox shape r) i = rowPower shape i + 1 := by
        simp only [rowPower, addBox, if_pos hi]
        omega
      rw [he, pow_succ, if_pos hi]
    · simp [rowPower, addBox, hi]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

private theorem detByRows {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) :
    M.det = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

private theorem jet_alternant {k : ℕ} (shape : Fin k → ℕ) :
    grothJet shape =
      jetPair (alternant shape)
        (∑ r : Fin k, (boxWeight shape r : Roots k) * alternant (addBox shape r)) := by
  classical
  unfold grothJet alternant
  simp only [detByRows, Matrix.of_apply, jetEntry, prodPair, intMulPair]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_sum, fst_pair]
  · simp only [TrivSqZeroExt.snd_sum, snd_pair, prod_addBox, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro σ _
    ring

private theorem addBox_of_antitone_failure {k : ℕ} {shape : Fin k → ℕ}
    (hShape : Antitone shape) {r : Fin k} (hr : ¬ Antitone (addBox shape r)) :
    ∃ p : Fin k, p.val + 1 = r.val ∧ shape p = shape r := by
  contrapose! hr
  intro i j hij
  by_cases hji : j = r
  · subst j
    by_cases hir : i = r
    · subst i
      exact le_rfl
    · have hi : i.val < r.val := show i < r from lt_of_le_of_ne hij hir
      let p : Fin k := ⟨r.val - 1, by have := r.isLt; omega⟩
      have hp : p.val + 1 = r.val := by dsimp [p]; omega
      have hip : i ≤ p := by change i.val ≤ p.val; omega
      have hpr : p ≤ r := by change p.val ≤ r.val; omega
      have hstrict := lt_of_le_of_ne (hShape hpr) (Ne.symm (hr p hp))
      have hle := hShape hip
      simp only [addBox, if_neg hir, Nat.add_zero, if_true]
      omega
  · simp only [addBox, if_neg hji, Nat.add_zero]
    exact le_trans (hShape hij) (Nat.le_add_right _ _)

private theorem shifted_zero {k : ℕ} {shape : Fin k → ℕ} {p r : Fin k}
    (hp : p.val + 1 = r.val) (heq : shape p = shape r) :
    alternant (addBox shape r) = 0 := by
  have hne : p ≠ r := fun h => by subst p; omega
  unfold alternant
  apply Matrix.det_zero_of_row_eq hne
  funext j
  simp only [Matrix.of_apply, rowPower, addBox, if_neg hne, Nat.add_zero, if_true]
  have hr := r.isLt
  have he : shape p + (k - 1 - p.val) = shape r + 1 + (k - 1 - r.val) := by omega
  rw [he]

private theorem empty_jet (k : ℕ) :
    grothJet (fun _ : Fin k => 0) = jetPair (alternant (fun _ : Fin k => 0)) 0 := by
  rw [jet_alternant]
  congr 1
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : r.val = 0
  · simp [boxWeight, hr]
  · have hlt := r.isLt
    let p : Fin k := ⟨r.val - 1, by omega⟩
    have hp : p.val + 1 = r.val := by dsimp [p]; omega
    rw [shifted_zero hp (rfl : (fun _ : Fin k => (0 : ℕ)) p = 0), mul_zero]

private theorem empty_alternant_ne_zero (k : ℕ) :
    alternant (fun _ : Fin k => 0) ≠ 0 := by
  classical
  have hroot : Function.Injective (root (k := k)) := by
    intro i j h
    exact MvPolynomial.X_injective ((IsFractionRing.injective _ _) h)
  have hm :
      (Matrix.of fun i j : Fin k => root j ^ rowPower (fun _ => 0) i) =
        (Matrix.transpose (Matrix.vandermonde (root (k := k)))).submatrix Fin.revPerm id := by
    ext i j
    simp [rowPower, Matrix.vandermonde, Fin.revPerm, Fin.val_rev, Nat.sub_sub, Nat.add_comm]
  unfold alternant
  rw [hm, Matrix.det_permute, Matrix.det_transpose]
  apply mul_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hroot)
  exact_mod_cast (Units.ne_zero (Equiv.Perm.sign (Fin.revPerm (n := k))))

private theorem chern_expansion {k : ℕ} (shape : Fin k → ℕ) :
    chernJet shape =
      jetPair (schur shape) (∑ r : Fin k, boxWeight shape r • schur (addBox shape r)) := by
  unfold chernJet
  rw [empty_jet, jet_alternant]
  have hInv : (jetPair (alternant (fun _ : Fin k => 0)) 0)⁻¹ =
      jetPair (alternant (fun _ : Fin k => 0))⁻¹ 0 := by
    apply TrivSqZeroExt.ext <;> simp [fst_pair, snd_pair]
  rw [hInv, mulPair]
  apply TrivSqZeroExt.ext
  · rfl
  · simp only [snd_pair, mul_zero, zero_add, schur, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hsmul (q : ℚ) (x : Roots k) : q • x = (q : Roots k) * x := by
      simpa only [Rat.cast_id, smul_eq_mul] using ratCast_smul_eq ℚ (Roots k) q x
    rw [hsmul]
    field_simp [empty_alternant_ne_zero k]
    <;> ring

end OMA.P_mo_195233

open OMA.S_mo_195233 OMA.P_mo_195233 in
theorem OMA.solution : type_of% @OMA.S_mo_195233.main := by
  classical
  intro k n _ shape hShape _
  rw [chern_expansion, fst_pair, snd_pair]
  refine ⟨rfl, ?_⟩
  simp only [map_sum, map_smul, Finset.sum_filter, cycle]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Antitone (addBox shape i)
  · by_cases hFit : Fits n (addBox shape i)
    · simp [hi, hFit]
    · have hmem : schur (addBox shape i) ∈ outsideRectangle k n :=
        Submodule.subset_span ⟨addBox shape i, ⟨hi, hFit⟩, rfl⟩
      have hz : (outsideRectangle k n).mkQ (schur (addBox shape i)) = 0 :=
        (Submodule.Quotient.mk_eq_zero (outsideRectangle k n)).2 hmem
      rw [hz]
      simp [hi, hFit]
  · obtain ⟨p, hp, he⟩ := addBox_of_antitone_failure hShape hi
    simp [hi, schur, shifted_zero hp he]
