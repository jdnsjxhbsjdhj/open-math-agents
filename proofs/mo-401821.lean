import OMAStatements.S_mo_401821
import Mathlib

open OMA.S_mo_401821

namespace OMAMo401821Proof

private lemma mul_jordanBlock {k : Type} [Field k] {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) k) (i : Fin a) (j : Fin b) :
    (X * jordanBlock k b) i j = if h : j.val = 0 then 0 else X i ⟨j.val - 1, by omega⟩ := by
  change ∑ l : Fin b, X i l * jordanBlock k b l j = _
  by_cases hj : j.val = 0
  · rw [dif_pos hj]
    exact Finset.sum_eq_zero fun l _ => by simp [jordanBlock, hj]
  · rw [dif_neg hj, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · dsimp only [jordanBlock]
      rw [if_pos (show j.val = j.val - 1 + 1 by omega), mul_one]
    · intro l _ hl
      have : j.val ≠ l.val + 1 := fun h => hl (Fin.ext (by dsimp only; omega))
      simp only [jordanBlock, this, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma jordanBlock_mul {k : Type} [Field k] {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) k) (i : Fin a) (j : Fin b) :
    (jordanBlock k a * X) i j = if h : i.val + 1 < a then X ⟨i.val + 1, h⟩ j else 0 := by
  change ∑ l : Fin a, jordanBlock k a i l * X l j = _
  by_cases hi : i.val + 1 < a
  · rw [dif_pos hi, Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp [jordanBlock]
    · intro l _ hl
      have : l.val ≠ i.val + 1 := fun h => hl (Fin.ext h)
      simp [jordanBlock, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hi]
    exact Finset.sum_eq_zero fun l _ => by
      have : l.val ≠ i.val + 1 := by omega
      simp [jordanBlock, this]

private lemma jordanHom_equiv (k : Type) [Field k] (a b : ℕ) :
    Nonempty (jordanHom k a b ≃ₗ[k] (Fin (min a b) → k)) := by
  let m : ℕ := min a b
  let mkMat : (Fin m → k) → Matrix (Fin a) (Fin b) k := fun c i j =>
    if h : j.val + m < i.val + b then 0
    else c ⟨j.val + m - (i.val + b), by omega⟩
  have hmk_mem : ∀ c : Fin m → k, mkMat c ∈ jordanHom k a b := by
    intro c; change mkMat c * jordanBlock k b = jordanBlock k a * mkMat c
    ext i j
    rw [mul_jordanBlock, jordanBlock_mul]
    by_cases hj : j.val = 0
    · rw [dif_pos hj]
      by_cases hi : i.val + 1 < a
      · rw [dif_pos hi]; simp only [mkMat, hj, zero_add]
        rw [dif_pos (by omega)]
      · rw [dif_neg hi]
    · rw [dif_neg hj]
      by_cases hi : i.val + 1 < a
      · rw [dif_pos hi]; simp only [mkMat]
        by_cases hcond : j.val + m < i.val + 1 + b
        · rw [dif_pos (by omega), dif_pos hcond]
        · rw [dif_neg (by omega), dif_neg hcond]
          congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg hi]; simp only [mkMat]
        rw [dif_pos (by omega)]
  let fromF : (Fin m → k) →ₗ[k] jordanHom k a b :=
    { toFun := fun c => ⟨mkMat c, hmk_mem c⟩
      map_add' := fun c1 c2 => Subtype.ext (Matrix.ext fun i j => by
        change mkMat (c1 + c2) i j = mkMat c1 i j + mkMat c2 i j
        simp only [mkMat]; split_ifs <;> simp)
      map_smul' := fun r c => Subtype.ext (Matrix.ext fun i j => by
        change mkMat (r • c) i j = r * mkMat c i j
        simp only [mkMat]; split_ifs <;> simp) }
  let toF : jordanHom k a b →ₗ[k] (Fin m → k) :=
    { toFun := fun X r => X.val ⟨0, by have := r.isLt; omega⟩ ⟨b - m + r.val, by have := r.isLt; omega⟩
      map_add' := fun X Y => rfl
      map_smul' := fun r X => rfl }
  have hdiag : ∀ (X : jordanHom k a b) (i : Fin a) (j : Fin b),
      X.val i j =
        if h : j.val + m < i.val + b then 0
        else X.val ⟨0, by omega⟩ ⟨b - m + (j.val + m - (i.val + b)), by omega⟩ := by
    intro X
    have hstep : ∀ (i : Fin a) (j : Fin b),
        (if h : j.val = 0 then (0 : k) else X.val i ⟨j.val - 1, by omega⟩) =
        (if h : i.val + 1 < a then X.val ⟨i.val + 1, h⟩ j else 0) := by
      intro i j
      have := congr_fun (congr_fun X.prop i) j
      rwa [mul_jordanBlock, jordanBlock_mul] at this
    intro i j
    by_cases hcond : j.val + m < i.val + b
    · rw [dif_pos hcond]
      by_cases hab : a ≤ b
      · -- m = a, so j + a < i + b; go down-right to i = a - 1
        have hma : m = a := Nat.min_eq_left hab
        have hbl : ∀ t : ℕ, ∀ (i : Fin a) (j : Fin b),
            a - 1 - i.val = t → j.val + a < i.val + b → X.val i j = 0 := by
          intro t
          induction t with
          | zero =>
            intro i j hit hlt
            have hia : ¬ i.val + 1 < a := by have := i.isLt; omega
            have hjb : j.val + 1 < b := by have := i.isLt; have := j.isLt; omega
            have hs := hstep i ⟨j.val + 1, hjb⟩
            rw [dif_neg (by dsimp only; omega), dif_neg hia] at hs
            simpa using hs
          | succ t' ih =>
            intro i j hit hlt
            have hia : i.val + 1 < a := by have := i.isLt; omega
            have hjb : j.val + 1 < b := by have := i.isLt; have := j.isLt; omega
            have hs := hstep i ⟨j.val + 1, hjb⟩
            rw [dif_neg (by dsimp only; omega), dif_pos hia] at hs
            have h1 : X.val i j = X.val ⟨i.val + 1, hia⟩ ⟨j.val + 1, hjb⟩ := by simpa using hs
            rw [h1]
            exact ih ⟨i.val + 1, hia⟩ ⟨j.val + 1, hjb⟩ (by dsimp only; omega) (by dsimp only; omega)
        exact hbl (a - 1 - i.val) i j rfl (by omega)
      · -- m = b < a, so j < i; go up-left to j = 0
        have hmb : m = b := Nat.min_eq_right (le_of_not_ge hab)
        have hbl : ∀ t : ℕ, ∀ (i : Fin a) (j : Fin b),
            j.val = t → j.val < i.val → X.val i j = 0 := by
          intro t
          induction t with
          | zero =>
            intro i j hj0 hlt
            have hip : i.val - 1 + 1 < a := by have := i.isLt; omega
            have hs := hstep ⟨i.val - 1, by omega⟩ j
            rw [dif_pos hj0, dif_pos hip] at hs
            have heq : (⟨i.val - 1 + 1, hip⟩ : Fin a) = i := Fin.ext (by dsimp only; omega)
            rw [heq] at hs; exact hs.symm
          | succ t' ih =>
            intro i j hjt hlt
            have hip : i.val - 1 + 1 < a := by have := i.isLt; omega
            have hs := hstep ⟨i.val - 1, by omega⟩ j
            rw [dif_neg (by omega), dif_pos hip] at hs
            have heq : (⟨i.val - 1 + 1, hip⟩ : Fin a) = i := Fin.ext (by dsimp only; omega)
            rw [heq] at hs
            rw [← hs]
            exact ih ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        exact hbl j.val i j rfl (by have := hmb ▸ hcond; omega)
    · rw [dif_neg hcond]
      have hup : ∀ t : ℕ, ∀ (i : Fin a) (j : Fin b),
          i.val = t → ¬ (j.val + m < i.val + b) →
          X.val i j = X.val ⟨0, by omega⟩ ⟨j.val - i.val, by omega⟩ := by
        intro t
        induction t with
        | zero =>
          intro i j hi0 _
          exact congrArg₂ X.val (Fin.ext hi0) (Fin.ext (by dsimp only; omega))
        | succ t' ih =>
          intro i j hit hge
          have hm : m = min a b := rfl
          have hprev : i.val - 1 + 1 < a := by omega
          have hs := hstep ⟨i.val - 1, by omega⟩ j
          rw [dif_neg (by omega), dif_pos hprev] at hs
          have hi_eq : (⟨i.val - 1 + 1, hprev⟩ : Fin a) = i := Fin.ext (by dsimp only; omega)
          rw [hi_eq] at hs
          rw [← hs, ih ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          exact congrArg (X.val ⟨0, by omega⟩) (Fin.ext (by dsimp only; omega))
      rw [hup i.val i j rfl hcond]
      exact congrArg (X.val ⟨0, by omega⟩) (Fin.ext (by dsimp only; omega))
  refine ⟨LinearEquiv.ofLinearMap fromF toF ?_ ?_ |>.symm⟩
  · apply LinearMap.ext; intro X; apply Subtype.ext; ext i j
    change mkMat (fun r => X.val ⟨0, by have := r.isLt; omega⟩ ⟨b - m + r.val, by have := r.isLt; omega⟩) i j = X.val i j
    rw [hdiag X i j]
  · apply LinearMap.ext; intro c; funext r
    change mkMat c ⟨0, by have := r.isLt; omega⟩ ⟨b - m + r.val, by have := r.isLt; omega⟩ = c r
    simp only [mkMat]
    rw [dif_neg (by have := r.isLt; omega)]
    exact congrArg c (Fin.ext (by have := r.isLt; dsimp only; omega))

private lemma jordanHom_finrank (k : Type) [Field k] (a b : ℕ) :
    Module.finrank k (jordanHom k a b) = min a b := by
  obtain ⟨e⟩ := jordanHom_equiv k a b
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  simp

private lemma jordanCent_finrank (k : Type) [Field k] (μ : List ℕ) :
    Module.finrank k (jordanCent k μ) = minSum μ := by
  let e : jordanCent k μ ≃ₗ[k]
      (∀ p : Fin μ.length × Fin μ.length, jordanHom k (μ.get p.1) (μ.get p.2)) :=
    { toFun := fun X p =>
        ⟨fun i j => X.val ⟨p.1, i⟩ ⟨p.2, j⟩, by
          ext i j
          have h := congr_fun (congr_fun X.prop ⟨p.1, i⟩) ⟨p.2, j⟩
          change (∑ l : Σ r : Fin μ.length, Fin (μ.get r), X.val ⟨p.1, i⟩ l * jordanDiag k μ l ⟨p.2, j⟩) =
            (∑ l : Σ r : Fin μ.length, Fin (μ.get r), jordanDiag k μ ⟨p.1, i⟩ l * X.val l ⟨p.2, j⟩) at h
          rw [Fintype.sum_sigma, Fintype.sum_sigma] at h
          rw [Finset.sum_eq_single p.2] at h
          · rw [Finset.sum_eq_single p.1] at h
            · simp only [jordanDiag, dif_pos rfl, true_and] at h
              change (∑ x, X.val ⟨p.1, i⟩ ⟨p.2, x⟩ * jordanBlock k (μ.get p.2) x j) =
                ∑ x, jordanBlock k (μ.get p.1) i x * X.val ⟨p.1, x⟩ ⟨p.2, j⟩
              exact h
            · intro r _ hr
              exact Finset.sum_eq_zero fun l _ => by simp [jordanDiag, hr.symm]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro r _ hr
            exact Finset.sum_eq_zero fun l _ => by simp [jordanDiag, hr]
          · intro h'; exact absurd (Finset.mem_univ _) h'⟩
      invFun := fun f =>
        ⟨fun ⟨r1, i⟩ ⟨r2, j⟩ => (f (r1, r2)).val i j, by
          ext ⟨r1, i⟩ ⟨r2, j⟩
          change (∑ l : Σ r : Fin μ.length, Fin (μ.get r), (f (r1, l.1)).val i l.2 * jordanDiag k μ l ⟨r2, j⟩) =
            (∑ l : Σ r : Fin μ.length, Fin (μ.get r), jordanDiag k μ ⟨r1, i⟩ l * (f (l.1, r2)).val l.2 j)
          rw [Fintype.sum_sigma, Fintype.sum_sigma]
          rw [Finset.sum_eq_single r2, Finset.sum_eq_single r1]
          · have hf := congr_fun (congr_fun (f (r1, r2)).prop i) j
            simpa [jordanDiag, Matrix.mul_apply, jordanBlock] using hf
          · intro r _ hr
            exact Finset.sum_eq_zero fun l _ => by simp [jordanDiag, hr.symm]
          · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro r _ hr
            exact Finset.sum_eq_zero fun l _ => by simp [jordanDiag, hr]
          · intro h'; exact absurd (Finset.mem_univ _) h'⟩
      left_inv := fun X => Subtype.ext (Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ => rfl)
      right_inv := fun f => funext fun ⟨_, _⟩ => Subtype.ext (Matrix.ext fun _ _ => rfl)
      map_add' := fun X Y => funext fun ⟨_, _⟩ => Subtype.ext (Matrix.ext fun _ _ => rfl)
      map_smul' := fun c X => funext fun ⟨_, _⟩ => Subtype.ext (Matrix.ext fun _ _ => rfl) }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  simp_rw [jordanHom_finrank]
  rw [Fintype.sum_prod_type]
  rfl

private lemma s3_part :
    (∀ x y : Equiv.Perm (Fin 3), twoSidedRel x y ↔ rskShape x = rskShape y) ∧
    (∀ x y : Equiv.Perm (Fin 3), Relation.EqvGen klLeftEdge x y → descR x = descR y) ∧
    (∀ μ ∈ ([[3], [2, 1], [1, 1, 1]] : List (List ℕ)),
      2 * aVal μ + μ.sum = minSum μ ∧ (9 - minSum μ) = 2 * (3 - aVal μ)) := by
  have hleft_descR : ∀ x y : Equiv.Perm (Fin 3), Relation.EqvGen klLeftEdge x y → descR x = descR y := by
    intro x y h
    induction h with
    | rel a b hab => exact hab.2
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hshape_edge : ∀ a b : Equiv.Perm (Fin 3),
      (klLeftEdge a b ∨ klLeftEdge a⁻¹ b⁻¹) → rskShape a = rskShape b := by
    intro a b h
    have hd : ∀ x y : Equiv.Perm (Fin 3), klLeftEdge x y → rskShape x = rskShape y := by
      intro x y hxy
      have hdesc : descR x = descR y := hxy.2
      have hcard : ∀ w : Equiv.Perm (Fin 3),
          rskShape w = 0 ↔ descR w = ∅ := by decide
      have hcard2 : ∀ w : Equiv.Perm (Fin 3),
          rskShape w = 2 ↔ descR w = Finset.univ := by decide
      have h0 : rskShape x = 0 ↔ rskShape y = 0 := by rw [hcard, hcard, hdesc]
      have h2 : rskShape x = 2 ↔ rskShape y = 2 := by rw [hcard2, hcard2, hdesc]
      have hx := (rskShape x).isLt
      have hy := (rskShape y).isLt
      apply Fin.ext; omega
    have hinv_shape : ∀ w : Equiv.Perm (Fin 3), rskShape w⁻¹ = rskShape w := by decide
    rcases h with h1 | h2
    · exact hd a b h1
    · rw [← hinv_shape a, ← hinv_shape b]; exact hd a⁻¹ b⁻¹ h2
  have hs01 : twoSidedRel (sRefl 0) (sRefl 1 * sRefl 0) :=
    Relation.EqvGen.rel _ _ (Or.inl (by unfold klLeftEdge; refine ⟨Or.inl ⟨by decide, 1, Or.inr rfl⟩, by decide⟩))
  have hs10 : twoSidedRel (sRefl 1) (sRefl 0 * sRefl 1) :=
    Relation.EqvGen.rel _ _ (Or.inl (by unfold klLeftEdge; refine ⟨Or.inl ⟨by decide, 0, Or.inr rfl⟩, by decide⟩))
  have hs0_01 : twoSidedRel (sRefl 0) (sRefl 0 * sRefl 1) :=
    Relation.EqvGen.rel _ _ (Or.inr (by
      have hi0 : (sRefl 0)⁻¹ = sRefl 0 := by decide
      have hi01 : (sRefl 0 * sRefl 1)⁻¹ = sRefl 1 * sRefl 0 := by decide
      rw [hi0, hi01]
      unfold klLeftEdge; refine ⟨Or.inl ⟨by decide, 1, Or.inr rfl⟩, by decide⟩))
  have hmid : ∀ x y : Equiv.Perm (Fin 3), rskShape x = 1 → rskShape y = 1 → twoSidedRel x y := by
    have hconn : ∀ w : Equiv.Perm (Fin 3), rskShape w = 1 → twoSidedRel w (sRefl 0) := by
      intro w hw
      have hcases : w = sRefl 0 ∨ w = sRefl 1 ∨ w = sRefl 0 * sRefl 1 ∨ w = sRefl 1 * sRefl 0 := by
        revert w hw; decide
      rcases hcases with rfl | rfl | rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.trans _ _ _ hs10 (Relation.EqvGen.symm _ _ hs0_01)
      · exact Relation.EqvGen.symm _ _ hs0_01
      · exact Relation.EqvGen.symm _ _ hs01
    intro x y hx hy
    exact Relation.EqvGen.trans _ _ _ (hconn x hx) (Relation.EqvGen.symm _ _ (hconn y hy))
  refine ⟨?_, hleft_descR, ?_⟩
  · intro x y; constructor
    · intro h
      induction h with
      | rel a b hab => exact hshape_edge a b hab
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · intro hsh
      have h0_eq : ∀ z : Equiv.Perm (Fin 3), rskShape z = 0 → z = 1 := by decide
      have h2_eq : ∀ z : Equiv.Perm (Fin 3), rskShape z = 2 → z = sRefl 0 * sRefl 1 * sRefl 0 := by decide
      by_cases h0 : rskShape x = 0
      · rw [h0_eq x h0, h0_eq y (hsh.symm.trans h0)]; exact Relation.EqvGen.refl _
      · by_cases h2 : rskShape x = 2
        · rw [h2_eq x h2, h2_eq y (hsh.symm.trans h2)]; exact Relation.EqvGen.refl _
        · have h1x : rskShape x = 1 := Fin.ext (by have := (rskShape x).isLt; omega)
          have h1y : rskShape y = 1 := hsh.symm.trans h1x
          exact hmid x y h1x h1y
  · intro μ hμ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
    rcases hμ with rfl | rfl | rfl <;> decide

end OMAMo401821Proof

theorem OMA.solution : type_of% @OMA.S_mo_401821.main :=
  ⟨OMAMo401821Proof.jordanHom_finrank, OMAMo401821Proof.jordanCent_finrank, OMAMo401821Proof.s3_part⟩
