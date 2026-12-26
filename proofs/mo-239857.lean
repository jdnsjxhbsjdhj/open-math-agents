import OMAStatements.S_mo_239857

open OMA.S_mo_239857

namespace OMA.P_mo_239857

open Filter Topology

variable {n : ℕ}

/-! ### The Hodge star -/

lemma rows_upd (a w : Fin n → E n) (i : Fin n) (x : E n) :
    rows (Sum.elim a (Function.update w i x)) =
      (rows (Sum.elim a w)).updateRow (Sum.inr i) (fun j => x j) := by
  ext k j
  rcases k with k | k
  · rw [Matrix.updateRow_ne (by simp)]
    rfl
  · by_cases h : k = i
    · subst h
      rw [Matrix.updateRow_self]
      change (Function.update w k x k) j = x j
      rw [Function.update_self]
    · rw [Matrix.updateRow_ne (by simpa using h)]
      change (Function.update w i x k) j = w k j
      rw [Function.update_of_ne h]

/-- the determinant as an alternating form in the last n vectors, algebraic version -/
def Da (a : Fin n → E n) : E n [⋀^Fin n]→ₗ[ℝ] ℝ where
  toFun w := (rows (Sum.elim a w)).det
  map_update_add' := by
    intro inst w i x y
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin n)
    rw [rows_upd, rows_upd, rows_upd, ← Matrix.det_updateRow_add]
    rfl
  map_update_smul' := by
    intro inst w i c x
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin n)
    rw [rows_upd, rows_upd, smul_eq_mul, ← Matrix.det_updateRow_smul]
    rfl
  map_eq_zero_of_eq' := by
    intro w i j h hij
    refine Matrix.det_zero_of_row_eq (i := Sum.inr i) (j := Sum.inr j) (by simpa using hij) ?_
    ext k
    simp [rows, h]

lemma Da_cont (a : Fin n → E n) : Continuous fun w : Fin n → E n => (rows (Sum.elim a w)).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  rcases i with i | i
  · exact (continuous_const : Continuous fun _ : Fin n → E n => a i j)
  · exact (PiLp.continuous_apply 2 (fun _ : Idx n => ℝ) j).comp (continuous_apply i)

/-- the determinant as an alternating form in the last n vectors -/
def D (a : Fin n → E n) : Alt n := { Da a with cont := Da_cont a }

lemma D_apply (a w : Fin n → E n) : D a w = (rows (Sum.elim a w)).det := rfl

/-- the standard basis -/
noncomputable def bv (j : Idx n) : E n := EuclideanSpace.single j 1

lemma sum_bv (v : E n) : ∑ j, v j • bv j = v := by
  ext k
  simp [bv, Pi.single_apply, -Fintype.sum_sum_type]

lemma expandC (ψ : Alt n) (b : Idx n → E n) (c : Fin n → Idx n → ℝ) :
    ψ (fun i => ∑ k, c i k • b k) =
      ∑ f : Fin n → Idx n, (∏ i, c i (f i)) * ψ (fun i => b (f i)) := by
  rw [ContinuousAlternatingMap.map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [ContinuousAlternatingMap.map_smul_univ, smul_eq_mul]

lemma expand (ψ : Alt n) (v : Fin n → E n) :
    ψ v = ∑ f : Fin n → Idx n, (∏ i, v i (f i)) * ψ (fun i => bv (f i)) := by
  rw [← expandC ψ bv (fun i k => v i k)]
  congr 1
  funext i
  exact (sum_bv (v i)).symm

lemma sign_comm : Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n) : Equiv.Perm (Idx n)) =
    (-1 : ℤˣ) ^ n := by
  have h : Equiv.Perm.sign (Equiv.prodCongrLeft
      (fun _ : Fin n => Equiv.swap false true)) = (-1 : ℤˣ) ^ n := by
    rw [Equiv.Perm.sign_prodCongrLeft]
    simp [Equiv.Perm.sign_swap]
  rw [← h]
  refine (Equiv.Perm.sign_eq_sign_of_equiv _ _ (Equiv.boolProdEquivSum (Fin n)) ?_).symm
  rintro ⟨_ | _, i⟩ <;> rfl

lemma det_swap (a w : Fin n → E n) :
    (rows (Sum.elim a w)).det = (-1 : ℝ) ^ n * (rows (Sum.elim w a)).det := by
  have h : rows (Sum.elim a w) =
      (rows (Sum.elim w a)).submatrix (Equiv.sumComm (Fin n) (Fin n) : Equiv.Perm (Idx n)) id := by
    ext i j
    rcases i with i | i <;> rfl
  rw [h, Matrix.det_permute, sign_comm]
  push_cast
  ring

lemma det_expand (v w : Fin n → E n) : (rows (Sum.elim v w)).det =
    ∑ f : Fin n → Idx n, (∏ i, v i (f i)) * D (fun i => bv (f i)) w := by
  have h := expand (D w) v
  rw [D_apply] at h
  rw [det_swap, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [D_apply, D_apply, det_swap w, ← mul_assoc, ← mul_assoc, mul_comm ((-1 : ℝ) ^ n), mul_assoc,
    mul_assoc, ← mul_assoc ((-1 : ℝ) ^ n), ← mul_pow]
  norm_num

/-- an elementary endomorphism -/
noncomputable def K (f h : Fin n → Idx n) : Alt n →L[ℝ] Alt n :=
  (ContinuousAlternatingMap.apply ℝ (E n) ℝ (fun i => bv (f i))).smulRight (D fun i => bv (h i))

/-- the Hodge star of the inner product with matrix G -/
noncomputable def star (G : Matrix (Idx n) (Idx n) ℝ) : Alt n →L[ℝ] Alt n :=
  ∑ f : Fin n → Idx n, ∑ h : Fin n → Idx n,
    (((n.factorial : ℝ)⁻¹ * Real.sqrt G.det) * ∏ i, G⁻¹ (f i) (h i)) • K f h

lemma star_cont (g : T n → Matrix (Idx n) (Idx n) ℝ) (hg : Continuous g)
    (hp : ∀ x, (g x).PosDef) : Continuous fun x => star (g x) := by
  have hd : Continuous fun x => (g x).det := hg.matrix_det
  have hi : ∀ i j, Continuous fun x => (g x)⁻¹ i j := by
    intro i j
    have : (fun x => (g x)⁻¹ i j) = fun x => ((g x).det)⁻¹ * (g x).adjugate i j := by
      funext x
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [this]
    exact (hd.inv₀ fun x => (hp x).det_pos.ne').mul (hg.matrix_adjugate.matrix_elem i j)
  have : ContinuousAdd (Alt n →L[ℝ] Alt n) :=
    ContinuousLinearMap.topologicalAddGroup.toContinuousAdd
  unfold star
  refine continuous_finset_sum _ fun f _ => continuous_finset_sum _ fun h _ => ?_
  have hc : Continuous fun x => ((n.factorial : ℝ)⁻¹ * Real.sqrt (g x).det) *
      ∏ i, (g x)⁻¹ (f i) (h i) :=
    (continuous_const.mul (Real.continuous_sqrt.comp hd)).mul
      (continuous_finset_prod _ fun i _ => hi _ _)
  exact hc.smul (continuous_const : Continuous fun _ : T n => K f h)

lemma star_apply (G : Matrix (Idx n) (Idx n) ℝ) (ψ : Alt n) (w : Fin n → E n) :
    star G ψ w = ((n.factorial : ℝ)⁻¹ * Real.sqrt G.det) *
      ∑ f : Fin n → Idx n, ∑ h : Fin n → Idx n, (∏ i, G⁻¹ (f i) (h i)) *
        (ψ (fun i => bv (f i)) * D (fun i => bv (h i)) w) := by
  rw [star, ContinuousLinearMap.sum_apply, ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [ContinuousLinearMap.sum_apply, ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousAlternatingMap.smul_apply, K,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.apply_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

lemma sum_perm (ψ : Alt n) (b : Idx n → E n) :
    ∑ l : Fin n → Idx n, ψ (fun i => b (l i)) *
      (rows (Sum.elim (fun i => b (l i)) fun i => b (Sum.inr i))).det =
    (n.factorial : ℝ) * (ψ (fun i => b (Sum.inl i)) * (rows b).det) := by
  have key : ∑ σ : Equiv.Perm (Fin n), ψ (fun i => b (Sum.inl i)) * (rows b).det =
      ∑ l : Fin n → Idx n, ψ (fun i => b (l i)) *
        (rows (Sum.elim (fun i => b (l i)) fun i => b (Sum.inr i))).det := by
    refine Fintype.sum_of_injective (fun (σ : Equiv.Perm (Fin n)) i => Sum.inl (σ i)) ?_ _ _ ?_ ?_
    · intro σ τ h
      ext i
      exact congrArg Fin.val (Sum.inl_injective (congrFun h i))
    · intro l hl
      set m : Idx n → Idx n := Sum.elim l Sum.inr with hm
      have hr : rows (Sum.elim (fun i => b (l i)) fun i => b (Sum.inr i)) =
          Matrix.of fun k j => b (m k) j := by
        ext k j
        rcases k with k | k <;> rfl
      by_cases hinj : Function.Injective m
      · exfalso
        have h1 : ∀ i, ∃ j, l i = Sum.inl j := by
          intro i
          rcases h : l i with j | j
          · exact ⟨j, rfl⟩
          · have : m (Sum.inl i) = m (Sum.inr j) := h
            exact absurd (hinj this) (by simp)
        choose s hs using h1
        have hsi : Function.Injective s := by
          intro i j hij
          have : m (Sum.inl i) = m (Sum.inl j) := by
            change l i = l j
            rw [hs, hs, hij]
          exact Sum.inl_injective (hinj this)
        exact hl ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hsi),
          funext fun i => (hs i).symm⟩
      · rw [Function.Injective] at hinj
        push Not at hinj
        obtain ⟨i, j, hij, hne⟩ := hinj
        rw [hr, Matrix.det_zero_of_row_eq hne, mul_zero]
        ext k
        simp [hij]
    · intro σ
      have h1 : ψ (fun i => b (Sum.inl (σ i))) =
          Equiv.Perm.sign σ • ψ (fun i => b (Sum.inl i)) :=
        ψ.toAlternatingMap.map_perm (fun i => b (Sum.inl i)) σ
      have h2 : rows (Sum.elim (fun i => b (Sum.inl (σ i))) fun i => b (Sum.inr i)) =
          (rows b).submatrix (Equiv.sumCongr σ (1 : Equiv.Perm (Fin n)) : Equiv.Perm (Idx n)) id := by
        ext i j
        rcases i with i | i <;> rfl
      have h3 : Equiv.Perm.sign (Equiv.sumCongr σ (1 : Equiv.Perm (Fin n)) : Equiv.Perm (Idx n)) =
          Equiv.Perm.sign σ := by
        have := Equiv.Perm.sign_sumCongr σ (1 : Equiv.Perm (Fin n))
        rw [Equiv.Perm.sign_one, mul_one] at this
        exact this
      rw [h1, h2, Matrix.det_permute, h3]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [← key, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma star_frame (G : Matrix (Idx n) (Idx n) ℝ) (b : Idx n → E n) (hb : IsFrame G b) (ψ : Alt n) :
    star G ψ (fun i => b (Sum.inr i)) = ψ (fun i => b (Sum.inl i)) := by
  obtain ⟨h1, h2⟩ := hb
  have hG : G⁻¹ = (rows b).transpose * rows b := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_assoc, mul_eq_one_comm] at h1
    rw [← Matrix.mul_assoc]
    exact h1
  have hd : Real.sqrt G.det * (rows b).det = 1 := by
    have h3 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
    have h4 : G.det = ((rows b).det⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [h4, Real.sqrt_sq (inv_nonneg.2 h2.le), inv_mul_cancel₀ h2.ne']
  have hprod : ∀ f h : Fin n → Idx n, ∏ i, G⁻¹ (f i) (h i) =
      ∑ l : Fin n → Idx n, (∏ i, b (l i) (f i)) * ∏ i, b (l i) (h i) := by
    intro f h
    rw [hG]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.prod_mul_distrib
  have hsum : ∑ f : Fin n → Idx n, ∑ h : Fin n → Idx n, (∏ i, G⁻¹ (f i) (h i)) *
        (ψ (fun i => bv (f i)) * D (fun i => bv (h i)) (fun i => b (Sum.inr i))) =
      ∑ l : Fin n → Idx n, ψ (fun i => b (l i)) *
        (rows (Sum.elim (fun i => b (l i)) fun i => b (Sum.inr i))).det := by
    have hl : ∀ l : Fin n → Idx n, ψ (fun i => b (l i)) *
        (rows (Sum.elim (fun i => b (l i)) fun i => b (Sum.inr i))).det =
        ∑ f : Fin n → Idx n, ∑ h : Fin n → Idx n, ((∏ i, b (l i) (f i)) * ∏ i, b (l i) (h i)) *
          (ψ (fun i => bv (f i)) * D (fun i => bv (h i)) (fun i => b (Sum.inr i))) := by
      intro l
      rw [expand ψ, det_expand, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun h _ => ?_
      ring
    simp_rw [hl, hprod, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
  rw [star_apply, hsum, sum_perm]
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  calc _ = ((n.factorial : ℝ)⁻¹ * n.factorial) * (Real.sqrt G.det * (rows b).det) *
        ψ (fun i => b (Sum.inl i)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hf, hd, one_mul, one_mul]

/-- the defining property of the Hodge star at one point -/
def Hs (G : Matrix (Idx n) (Idx n) ℝ) (J : Alt n → Alt n) : Prop :=
  ∀ b, IsFrame G b → ∀ ψ : Alt n, J ψ (fun i => b (Sum.inr i)) = ψ (fun i => b (Sum.inl i))

/-- orthonormal, without orientation -/
def Orth (G : Matrix (Idx n) (Idx n) ℝ) (b : Idx n → E n) : Prop :=
  rows b * G * (rows b).transpose = 1

lemma orth_det {G : Matrix (Idx n) (Idx n) ℝ} {b : Idx n → E n} (h : Orth G b) :
    (rows b).det ≠ 0 := by
  intro h0
  have h3 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, h0, Matrix.det_one] at h3
  simp at h3

/-- change the sign of the first vector -/
def flip (hn : 0 < n) (b : Idx n → E n) : Idx n → E n :=
  Sum.elim (Function.update (fun i => b (Sum.inl i)) ⟨0, hn⟩ (-b (Sum.inl ⟨0, hn⟩)))
    fun i => b (Sum.inr i)

lemma rows_flip (hn : 0 < n) (b : Idx n → E n) : rows (flip hn b) =
    Matrix.diagonal (fun i : Idx n => if i = Sum.inl ⟨0, hn⟩ then (-1 : ℝ) else 1) * rows b := by
  ext i j
  rw [Matrix.diagonal_mul]
  rcases i with i | i
  · by_cases h : i = ⟨0, hn⟩
    · subst h
      change (Function.update (fun i => b (Sum.inl i)) ⟨0, hn⟩ (-b (Sum.inl ⟨0, hn⟩)) ⟨0, hn⟩) j = _
      rw [Function.update_self]
      simp [rows]
    · change (Function.update (fun i => b (Sum.inl i)) ⟨0, hn⟩ (-b (Sum.inl ⟨0, hn⟩)) i) j = _
      rw [Function.update_of_ne h]
      simp [rows, h]
  · change b (Sum.inr i) j = _
    simp [rows]

lemma flip_orth (hn : 0 < n) {G : Matrix (Idx n) (Idx n) ℝ} {b : Idx n → E n} (h : Orth G b) :
    Orth G (flip hn b) := by
  unfold Orth at *
  rw [rows_flip, Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc _ = Matrix.diagonal (fun i : Idx n => if i = Sum.inl ⟨0, hn⟩ then (-1 : ℝ) else 1) *
        (rows b * G * (rows b).transpose) *
        Matrix.diagonal (fun i : Idx n => if i = Sum.inl ⟨0, hn⟩ then (-1 : ℝ) else 1) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext i
        split_ifs <;> norm_num

lemma flip_det (hn : 0 < n) (b : Idx n → E n) : (rows (flip hn b)).det = -(rows b).det := by
  rw [rows_flip, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

lemma flip_inl (hn : 0 < n) (b : Idx n → E n) (ψ : Alt n) :
    ψ (fun i => flip hn b (Sum.inl i)) = -ψ (fun i => b (Sum.inl i)) := by
  change ψ (Function.update (fun i => b (Sum.inl i)) ⟨0, hn⟩ (-b (Sum.inl ⟨0, hn⟩))) = _
  have h := ψ.toAlternatingMap.map_update_smul (fun i => b (Sum.inl i)) ⟨0, hn⟩ (-1 : ℝ)
    (b (Sum.inl ⟨0, hn⟩))
  rw [Function.update_eq_self, neg_one_smul, neg_one_smul] at h
  exact h

lemma hs_neg (hn : 0 < n) {G : Matrix (Idx n) (Idx n) ℝ} {J : Alt n → Alt n} (hJ : Hs G J)
    {b : Idx n → E n} (hb : Orth G b) (hd : (rows b).det < 0) (ψ : Alt n) :
    J ψ (fun i => b (Sum.inr i)) = -ψ (fun i => b (Sum.inl i)) := by
  rw [← flip_inl hn]
  exact hJ (flip hn b) ⟨flip_orth hn hb, by rw [flip_det]; linarith⟩ ψ

lemma perm_orth {G : Matrix (Idx n) (Idx n) ℝ} {b : Idx n → E n} (h : Orth G b)
    (σ : Equiv.Perm (Idx n)) : Orth G fun i => b (σ i) := by
  unfold Orth at *
  have : rows (fun i => b (σ i)) = (rows b).submatrix σ id := rfl
  rw [this]
  have h2 := congrArg (fun M : Matrix (Idx n) (Idx n) ℝ => M.submatrix σ σ) h
  simp only [Matrix.submatrix_one_equiv] at h2
  rw [← h2]
  rfl

lemma extend_perm (v : Fin n → Idx n) (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Idx n), ∀ i, σ (Sum.inr i) = v i := by
  classical
  let e : {x : Idx n // x ∈ Set.range (Sum.inr : Fin n → Idx n)} ≃ {x : Idx n // x ∈ Set.range v} :=
    (Equiv.ofInjective _ Sum.inr_injective).symm.trans (Equiv.ofInjective v hv)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩]
  have : (⟨Sum.inr i, ⟨i, rfl⟩⟩ : {x : Idx n // x ∈ Set.range (Sum.inr : Fin n → Idx n)}) =
      Equiv.ofInjective _ Sum.inr_injective i := rfl
  rw [this]
  simp [e]

/-- forms which agree on the second halves of all frames are equal -/
lemma alt_ext (hn : 0 < n) {G : Matrix (Idx n) (Idx n) ℝ} {b : Idx n → E n} (hb : Orth G b)
    {ψ χ : Alt n} (h : ∀ c, IsFrame G c → ψ (fun i => c (Sum.inr i)) = χ (fun i => c (Sum.inr i))) :
    ψ = χ := by
  have h1 : ∀ c, Orth G c → ψ (fun i => c (Sum.inr i)) = χ (fun i => c (Sum.inr i)) := by
    intro c hc
    rcases lt_or_gt_of_ne (orth_det hc) with hd | hd
    · exact h (flip hn c) ⟨flip_orth hn hc, by rw [flip_det]; linarith⟩
    · exact h c ⟨hc, hd⟩
  have h2 : ∀ f : Fin n → Idx n, ψ (fun i => b (f i)) = χ (fun i => b (f i)) := by
    intro f
    by_cases hf : Function.Injective f
    · obtain ⟨σ, hσ⟩ := extend_perm f hf
      have := h1 _ (perm_orth hb σ)
      simpa only [hσ] using this
    · rw [Function.Injective] at hf
      push Not at hf
      obtain ⟨i, j, hij, hne⟩ := hf
      rw [ψ.map_eq_zero_of_eq _ (i := i) (j := j) (by simp [hij]) hne,
        χ.map_eq_zero_of_eq _ (i := i) (j := j) (by simp [hij]) hne]
  have hu : IsUnit (rows b).det := (orth_det hb).isUnit
  ext v
  have hv : v = fun i => ∑ k, (Matrix.vecMul (fun j => v i j) (rows b)⁻¹) k • b k := by
    funext i
    ext j
    have h3 : Matrix.vecMul (Matrix.vecMul (fun j => v i j) (rows b)⁻¹) (rows b) j = v i j := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    rw [← h3]
    simp [Matrix.vecMul, dotProduct, rows]
  rw [hv, expandC, expandC]
  exact Finset.sum_congr rfl fun f _ => by rw [h2]

open scoped MatrixOrder in
lemma exists_orth {G : Matrix (Idx n) (Idx n) ℝ} (hG : G.PosDef) : ∃ b : Idx n → E n, Orth G b := by
  obtain ⟨A, hA, rfl⟩ : ∃ A : Matrix (Idx n) (Idx n) ℝ, IsUnit A.det ∧ G = A.transpose * A := by
    have hs := hG.posSemidef
    obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hs.nonneg
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
    refine ⟨A, ?_, hA⟩
    have := hG.det_pos
    rw [hA, Matrix.det_mul] at this
    exact (right_ne_zero_of_mul this.ne').isUnit
  refine ⟨fun i => WithLp.toLp 2 fun j => (A.transpose)⁻¹ i j, ?_⟩
  have hr : rows (fun i => WithLp.toLp 2 fun j => (A.transpose)⁻¹ i j) = (A.transpose)⁻¹ := rfl
  have hu : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  rw [Orth, hr, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
    Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.mul_nonsing_inv _ hA]

lemma hs_unique (hn : 0 < n) {G : Matrix (Idx n) (Idx n) ℝ} (hG : G.PosDef) {J J' : Alt n → Alt n}
    (h : Hs G J) (h' : Hs G J') (ψ : Alt n) : J ψ = J' ψ := by
  obtain ⟨b, hb⟩ := exists_orth hG
  exact alt_ext hn hb fun c hc => by rw [h c hc, h' c hc]

lemma hs_sq (hn : 0 < n) {G : Matrix (Idx n) (Idx n) ℝ} (hG : G.PosDef) {J : Alt n → Alt n}
    (h : Hs G J) (ψ : Alt n) : J (J ψ) = (-1 : ℝ) ^ n • ψ := by
  obtain ⟨b, hb⟩ := exists_orth hG
  refine alt_ext hn hb fun c hc => ?_
  rw [h c hc]
  let d : Idx n → E n := fun i => c (Equiv.sumComm _ _ i)
  have hd : Orth G d := perm_orth hc.1 (Equiv.sumComm (Fin n) (Fin n))
  have hdet : (rows d).det = (-1 : ℝ) ^ n * (rows c).det := by
    have h1 : rows d = rows (Sum.elim (fun i => c (Sum.inr i)) fun i => c (Sum.inl i)) := by
      ext i j
      rcases i with i | i <;> rfl
    have h2 : rows c = rows (Sum.elim (fun i => c (Sum.inl i)) fun i => c (Sum.inr i)) := by
      ext i j
      rcases i with i | i <;> rfl
    rw [h1, det_swap, ← h2]
  change J ψ (fun i => d (Sum.inr i)) = (-1 : ℝ) ^ n * ψ (fun i => d (Sum.inl i))
  rcases neg_one_pow_eq_or ℝ n with hs | hs
  · rw [hs, one_mul] at hdet ⊢
    exact h d ⟨hd, hdet ▸ hc.2⟩ ψ
  · rw [hs, neg_one_mul] at hdet ⊢
    exact hs_neg hn h hd (by rw [hdet]; linarith [hc.2]) ψ

lemma hs_conf {G : Matrix (Idx n) (Idx n) ℝ} {J : Alt n →L[ℝ] Alt n} (h : Hs G J) {c : ℝ}
    (hc : 0 < c) : Hs (c • G) J := by
  intro b hb ψ
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hr : rows (fun i => Real.sqrt c • b i) = Real.sqrt c • rows b := by
    ext i j
    simp [rows]
  have hf : IsFrame G fun i => Real.sqrt c • b i := by
    constructor
    · rw [hr, ← hb.1, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Real.mul_self_sqrt hc.le, Matrix.mul_smul, Matrix.smul_mul]
    · rw [hr, Matrix.det_smul]
      exact mul_pos (pow_pos hs _) hb.2
  have h1 := h _ hf ψ
  rw [ContinuousAlternatingMap.map_smul_univ, ContinuousAlternatingMap.map_smul_univ] at h1
  have h2 : (∏ _i : Fin n, Real.sqrt c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => hs.ne'
  exact smul_right_injective ℝ h2 h1

/-! ### Density of small integral chains -/

/-- evaluation of a form on constant vectors -/
noncomputable def ev (u : Fin n → E n) : C(T n, Alt n) →L[ℝ] C(T n, ℝ) :=
  (ContinuousAlternatingMap.apply ℝ (E n) ℝ u).compLeftContinuous ℝ (T n)

lemma ev_apply (u : Fin n → E n) (φ : C(T n, Alt n)) (x : T n) : ev u φ x = φ x u := rfl

lemma ev_le {u : Fin n → E n} (hu : Orthonormal ℝ u) (φ : C(T n, Alt n)) (x : T n) :
    |φ x u| ≤ ‖φ‖ := by
  have h := (φ x).le_opNorm u
  rw [Finset.prod_congr rfl fun i _ => hu.1 i, Finset.prod_const_one, mul_one] at h
  exact h.trans (φ.norm_coe_le_norm x)

lemma proj_cont : Continuous (proj : E n → T n) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

lemma coe_norm_le (r : ℝ) : ‖(r : UnitAddCircle)‖ ≤ |r| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le r 0

lemma proj_norm (v : E n) : ‖proj v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact (coe_norm_le _).trans (PiLp.norm_apply_le v i)

/-- the parametrised cube -/
noncomputable def pt (c : Cube n) (t : Fin n → ℝ) : T n := c.p + proj (∑ i, (c.s * t i) • c.u i)

lemma pt_cont (c : Cube n) : Continuous (pt c) := by
  refine continuous_const.add (proj_cont.comp ?_)
  exact continuous_finset_sum _ fun i _ =>
    (continuous_const.mul (continuous_apply i)).smul continuous_const

lemma pt_dist (c : Cube n) {t : Fin n → ℝ} (ht : t ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    dist (pt c t) c.p ≤ n * c.s := by
  rw [pt, dist_eq_norm, add_sub_cancel_left]
  refine (proj_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ c.s fun i _ => ?_).trans (by simp)
  rw [norm_smul, c.orth.1 i, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos c.s_pos,
    abs_of_nonneg (ht.1 i)]
  exact mul_le_of_le_one_right c.s_pos.le (ht.2 i)

/-- the mean value over a cube -/
noncomputable def avg (c : Cube n) (φ : C(T n, Alt n)) : ℝ :=
  ∫ t in Set.Icc (0 : Fin n → ℝ) 1, φ (pt c t) c.u

lemma int_eq (c : Cube n) (φ : C(T n, Alt n)) : c.int φ = c.s ^ n * avg c φ := by
  rw [avg, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change φ (pt c t) (fun i => c.s • c.u i) = _
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp

lemma cube_vol : MeasureTheory.volume.real (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
  rw [MeasureTheory.measureReal_def, Real.volume_Icc_pi]
  simp

lemma cube_int (c : Cube n) (φ : C(T n, Alt n)) : MeasureTheory.IntegrableOn
    (fun t => φ (pt c t) c.u) (Set.Icc (0 : Fin n → ℝ) 1) :=
  ((ev c.u φ).continuous.comp (pt_cont c)).integrableOn_Icc

lemma avg_near (c : Cube n) (φ : C(T n, Alt n)) (a η : ℝ)
    (h : ∀ t ∈ Set.Icc (0 : Fin n → ℝ) 1, |φ (pt c t) c.u - a| ≤ η) : |avg c φ - a| ≤ η := by
  have hfin : MeasureTheory.volume (Set.Icc (0 : Fin n → ℝ) 1) < ⊤ := isCompact_Icc.measure_lt_top
  have h1 : avg c φ - a = ∫ t in Set.Icc (0 : Fin n → ℝ) 1, (φ (pt c t) c.u - a) := by
    rw [MeasureTheory.integral_sub (cube_int c φ) (MeasureTheory.integrableOn_const hfin.ne),
      MeasureTheory.setIntegral_const, cube_vol, one_smul, avg]
  rw [h1]
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := η)
    (f := fun t => φ (pt c t) c.u - a) hfin h
  rwa [cube_vol, mul_one] at this

lemma avg_le (c : Cube n) (φ : C(T n, Alt n)) : |avg c φ| ≤ ‖φ‖ := by
  have := avg_near c φ 0 ‖φ‖ fun t _ => by rw [sub_zero]; exact ev_le c.orth φ _
  rwa [sub_zero] at this

lemma int_add (c : Cube n) (φ χ : C(T n, Alt n)) : c.int (φ + χ) = c.int φ + c.int χ := by
  rw [int_eq, int_eq, int_eq, ← mul_add]
  congr 1
  exact MeasureTheory.integral_add (cube_int c φ) (cube_int c χ)

lemma int_smul (c : Cube n) (r : ℝ) (φ : C(T n, Alt n)) : c.int (r • φ) = r * c.int φ := by
  rw [int_eq, int_eq, mul_left_comm]
  congr 1
  exact MeasureTheory.integral_const_mul _ _

lemma cur_add (S : Chain n) (φ χ : C(T n, Alt n)) : cur S (φ + χ) = cur S φ + cur S χ := by
  induction S with
  | nil => simp [cur]
  | cons a S ih =>
    simp only [cur, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, int_add]
    ring

lemma cur_smul (S : Chain n) (r : ℝ) (φ : C(T n, Alt n)) : cur S (r • φ) = r * cur S φ := by
  induction S with
  | nil => simp [cur]
  | cons a S ih =>
    simp only [cur, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, int_smul]
    ring

lemma cur_le (S : Chain n) (φ : C(T n, Alt n)) : |cur S φ| ≤ mass S * ‖φ‖ := by
  induction S with
  | nil => simp [cur, mass]
  | cons a S ih =>
    simp only [cur, mass, List.map_cons, List.sum_cons] at ih ⊢
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ih
    rw [int_eq, abs_mul, abs_mul, abs_of_pos (pow_pos a.2.s_pos n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (avg_le _ _)
      (pow_pos a.2.s_pos n).le) (abs_nonneg _)

lemma cur_append (S S' : Chain n) (φ : C(T n, Alt n)) : cur (S ++ S') φ = cur S φ + cur S' φ := by
  simp [cur]

lemma mass_append (S S' : Chain n) : mass (S ++ S') = mass S + mass S' := by
  simp [mass]

/-- a tangent vector is a bounded linear functional -/
lemma tangent_clm {L : C(T n, Alt n) → ℝ} (h : IsTangent L) :
    ∃ L' : C(T n, Alt n) →L[ℝ] ℝ, ∀ φ, L φ = L' φ := by
  obtain ⟨S, C, hC, hS⟩ := h
  let l : C(T n, Alt n) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun φ χ => by
        refine tendsto_nhds_unique (hS (φ + χ)) (((hS φ).add (hS χ)).congr fun ε => ?_)
        rw [cur_add, add_div]
      map_smul' := fun r φ => by
        refine tendsto_nhds_unique (hS (r • φ)) (((hS φ).const_mul r).congr fun ε => ?_)
        rw [cur_smul, mul_div_assoc] }
  have hb : ∀ φ, ‖l φ‖ ≤ C * ‖φ‖ := ?_
  · have hc : Continuous l := AddMonoidHomClass.continuous_of_bound l C hb
    exact ⟨⟨l, hc⟩, fun φ => rfl⟩
  intro φ
  refine le_of_tendsto (hS φ).norm ?_
  filter_upwards [hC, self_mem_nhdsWithin] with ε h1 h2
  have h2 : 0 < ε := h2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  refine (cur_le _ _).trans ?_
  calc _ ≤ C * ε * ‖φ‖ := by gcongr
    _ = _ := by ring

/-- a bounded functional on functions is close to a finite combination of point evaluations -/
lemma discretize (l : C(T n, ℝ) →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : Finset (T n)) (c : t → ℝ), ∑ i, |c i| ≤ ‖l‖ ∧
      ∀ (u : C(T n, ℝ)) (η : ℝ), (∀ x y, dist x y ≤ δ → |u x - u y| ≤ η) →
        |∑ i, c i * u i - l u| ≤ ‖l‖ * η := by
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : T n => Metric.ball x δ)
    fun x _ => Metric.ball_mem_nhds x hδ
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := (Set.univ : Set (T n))) isClosed_univ
    (fun i : t => Metric.ball (i : T n) δ) (fun i => Metric.isOpen_ball) (by
      intro x hx
      have := ht hx
      simp only [Set.mem_iUnion] at this ⊢
      obtain ⟨y, hy, hxy⟩ := this
      exact ⟨⟨y, hy⟩, hxy⟩)
  have hsum : ∀ x, ∑ i, ρ i x = 1 := by
    intro x
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (Set.mem_univ x)
  refine ⟨t, fun i => l (ρ i), ?_, ?_⟩
  · let s : t → ℝ := fun i => if 0 ≤ l (ρ i) then 1 else -1
    have h1 : ∑ i, |l (ρ i)| = l (∑ i, s i • ρ i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases h : 0 ≤ l (ρ i)
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (not_le.1 h)]
    rw [h1]
    refine (le_abs_self _).trans ((l.le_opNorm _).trans ?_)
    refine mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_)
    rw [ContinuousMap.sum_apply]
    refine (norm_sum_le _ _).trans (le_of_le_of_eq (Finset.sum_le_sum fun i _ => ?_) (hsum x))
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg (ρ.nonneg i x)]
    have : ‖s i‖ = 1 := by by_cases h : 0 ≤ l (ρ i) <;> simp [s, h]
    rw [this, one_mul]
  · intro u η hu
    have hη : 0 ≤ η := (abs_nonneg _).trans (hu 0 0 (by simpa using hδ.le))
    have h1 : ∑ i : t, l (ρ i) * u i - l u = l (∑ i : t, u i • ρ i - u) := by
      rw [map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [h1]
    refine (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousMap.norm_le _ hη).2 fun x => ?_
    have h2 : (∑ i : t, u i • ρ i - u) x = ∑ i : t, (u i - u x) * ρ i x := by
      rw [ContinuousMap.sub_apply, ContinuousMap.sum_apply]
      simp only [ContinuousMap.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hsum, mul_one]
    rw [h2]
    calc _ ≤ ∑ i : t, ‖(u i - u x) * ρ i x‖ := norm_sum_le _ _
      _ ≤ ∑ i, η * ρ i x := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg i x)]
          by_cases h0 : ρ i x = 0
          · simp [h0]
          · have hx : x ∈ Metric.ball (i : T n) δ := hρ i (subset_tsupport _ h0)
            refine mul_le_mul_of_nonneg_right (hu _ _ ?_) (ρ.nonneg i x)
            rw [dist_comm]
            exact (Metric.mem_ball.1 hx).le
      _ = η := by rw [← Finset.mul_sum, hsum, mul_one]

lemma approx (hn : 1 ≤ n) (l : C(T n, ℝ) →L[ℝ] ℝ) {u : Fin n → E n} (hu : Orthonormal ℝ u) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ S : Chain n, mass S ≤ (‖l‖ + 1) * ε ∧ ∀ (φ : C(T n, Alt n)) (η : ℝ),
      (∀ x y, dist x y ≤ n * ε → |φ x u - φ y u| ≤ η) →
        |cur S φ / ε - l (ev u φ)| ≤ ε * ‖φ‖ + 2 * ‖l‖ * η := by
  obtain ⟨t, c, hc, hl⟩ := discretize l h0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (Fintype.card t : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set s : ℝ := ε ^ 2 / (N + 1) with hs
  have hs0 : 0 < s := by positivity
  have hse : s ≤ ε ^ 2 := div_le_self (by positivity) (by linarith)
  have hse' : s ≤ ε := hse.trans (by nlinarith)
  have hsn : s ^ n ≤ s := pow_le_of_le_one hs0.le (hse'.trans h1.le) (by omega)
  have hsn0 : 0 < s ^ n := pow_pos hs0 n
  have hNs : N * s ^ n ≤ ε ^ 2 := by
    calc N * s ^ n ≤ (N + 1) * s := by gcongr; linarith
      _ = ε ^ 2 := by rw [hs]; field_simp
  let Q : t → Cube n := fun i => ⟨i, s, hs0, u, hu⟩
  let z : t → ℤ := fun i => ⌊c i * ε / s ^ n⌋
  have hz : ∀ i, |(z i : ℝ) * s ^ n - c i * ε| ≤ s ^ n := by
    intro i
    have h2 := Int.floor_le (c i * ε / s ^ n)
    have h3 := Int.lt_floor_add_one (c i * ε / s ^ n)
    rw [le_div_iff₀ hsn0] at h2
    rw [div_lt_iff₀ hsn0] at h3
    rw [abs_le]
    constructor <;> simp only [z] <;> nlinarith
  let S : Chain n := (Finset.univ : Finset t).toList.map fun i => (z i, Q i)
  have hcur : ∀ φ, cur S φ = ∑ i, (z i : ℝ) * (s ^ n * avg (Q i) φ) := by
    intro φ
    simp only [cur, S, List.map_map]
    rw [← Finset.sum_map_toList]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    change (z i : ℝ) * (Q i).int φ = _
    rw [int_eq]
  have hmass : mass S = ∑ i, |(z i : ℝ)| * s ^ n := by
    simp only [mass, S, List.map_map]
    rw [← Finset.sum_map_toList]
    rfl
  refine ⟨S, ?_, ?_⟩
  · rw [hmass]
    calc _ ≤ ∑ i, (|c i| * ε + s ^ n) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h2 := abs_sub_abs_le_abs_sub ((z i : ℝ) * s ^ n) (c i * ε)
          rw [abs_mul, abs_mul, abs_of_pos hsn0, abs_of_pos h0] at h2
          linarith [hz i]
      _ = (∑ i, |c i|) * ε + N * s ^ n := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ ≤ ‖l‖ * ε + ε ^ 2 := by gcongr
      _ ≤ _ := by nlinarith
  · intro φ η hη
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0 0 (by rw [dist_self]; positivity))
    have hdisc := hl (ev u φ) η fun x y hxy => hη x y (hxy.trans (by nlinarith))
    have hav : ∀ i, |avg (Q i) φ - φ i u| ≤ η := fun i =>
      avg_near (Q i) φ _ _ fun t ht => hη _ _ ((pt_dist (Q i) ht).trans (by
        change (n : ℝ) * s ≤ n * ε
        gcongr))
    have hdec : cur S φ / ε - l (ev u φ) =
        ∑ i, (((z i : ℝ) * s ^ n - c i * ε) / ε) * avg (Q i) φ +
        ∑ i, c i * (avg (Q i) φ - φ i u) + (∑ i, c i * ev u φ i - l (ev u φ)) := by
      rw [hcur, Finset.sum_div, ← add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ev_apply]
      field_simp
      ring
    rw [hdec]
    refine (abs_add_three _ _ _).trans ?_
    have e1 : |∑ i, (((z i : ℝ) * s ^ n - c i * ε) / ε) * avg (Q i) φ| ≤ ε * ‖φ‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _i : t, s ^ n / ε * ‖φ‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_div, abs_of_pos h0]
            exact mul_le_mul (div_le_div_of_nonneg_right (hz i) h0.le) (avg_le _ _) (abs_nonneg _)
              (by positivity)
        _ = N * s ^ n / ε * ‖φ‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ ε ^ 2 / ε * ‖φ‖ := by gcongr
        _ = _ := by field_simp
    have e2 : |∑ i, c i * (avg (Q i) φ - φ i u)| ≤ ‖l‖ * η := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i, |c i| * η := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hav i) (abs_nonneg _)
        _ = (∑ i, |c i|) * η := by rw [Finset.sum_mul]
        _ ≤ _ := by gcongr
    linarith

lemma tangent_ev (hn : 1 ≤ n) (l : C(T n, ℝ) →L[ℝ] ℝ) {u : Fin n → E n} (hu : Orthonormal ℝ u) :
    IsTangent fun φ => l (ev u φ) := by
  classical
  choose S hS hS' using fun ε : Set.Ioo (0 : ℝ) 1 => approx hn l hu ε.2.1 ε.2.2
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  refine ⟨fun ε => if h : ε ∈ Set.Ioo (0 : ℝ) 1 then S ⟨ε, h⟩ else [], ‖l‖ + 1, ?_, ?_⟩
  · filter_upwards [hev] with ε h
    rw [dif_pos h]
    exact hS ⟨ε, h⟩
  · intro φ
    rw [Metric.tendsto_nhds]
    intro r hr
    set η : ℝ := r / (4 * (‖l‖ + 1)) with hη
    have hl0 := norm_nonneg l
    have hη0 : 0 < η := by positivity
    have hη1 : 2 * ‖l‖ * η ≤ r / 2 := by
      have : η * (4 * (‖l‖ + 1)) = r := by rw [hη]; field_simp
      nlinarith
    obtain ⟨δ, hδ, hu'⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (ev u φ).continuous) η hη0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ / n :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r / (2 * (‖φ‖ + 1)) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hev, h2, h3] with ε h h2 h3
    rw [dif_pos h, Real.dist_eq]
    refine lt_of_le_of_lt (hS' ⟨ε, h⟩ φ η fun x y hxy => ?_) ?_
    · refine (hu' (lt_of_le_of_lt hxy ?_)).le
      rw [lt_div_iff₀ hn0] at h2
      change (n : ℝ) * ε < δ
      linarith
    · change ε * ‖φ‖ + 2 * ‖l‖ * η < r
      rw [lt_div_iff₀ (by positivity)] at h3
      nlinarith [norm_nonneg φ, h.1]

lemma tangent_add {L L' : C(T n, Alt n) → ℝ} (h : IsTangent L) (h' : IsTangent L') :
    IsTangent fun φ => L φ + L' φ := by
  obtain ⟨S, C, hC, hS⟩ := h
  obtain ⟨S', C', hC', hS'⟩ := h'
  refine ⟨fun ε => S ε ++ S' ε, C + C', ?_, fun φ => ?_⟩
  · filter_upwards [hC, hC'] with ε h1 h2
    rw [mass_append]
    linarith
  · refine ((hS φ).add (hS' φ)).congr fun ε => ?_
    rw [cur_append, add_div]

lemma tangent_zero : IsTangent fun _ : C(T n, Alt n) => (0 : ℝ) :=
  ⟨fun _ => [], 0, by simp [mass], fun φ => by simp [cur]⟩

lemma tangent_sum {ι : Type} (s : Finset ι) (L : ι → C(T n, Alt n) → ℝ)
    (h : ∀ i ∈ s, IsTangent (L i)) : IsTangent fun φ => ∑ i ∈ s, L i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tangent_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tangent_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- coordinate frames -/
noncomputable def fr (f : Fin n → Idx n) : Fin n → E n := fun i => EuclideanSpace.single (f i) 1

lemma fr_orth {f : Fin n → Idx n} (hf : Function.Injective f) : Orthonormal ℝ (fr f) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Idx n)).comp f hf

lemma fr_sep (ψ : Alt n) (h : ∀ f : {f : Fin n → Idx n // Function.Injective f}, ψ (fr f.1) = 0) :
    ψ = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (EuclideanSpace.basisFun (Idx n) ℝ).toBasis fun f hf => ?_
  have := h ⟨f, hf⟩
  have h1 : fr f = fun i => EuclideanSpace.single (f i) 1 := rfl
  rw [h1] at this
  simpa using this

lemma dual_basis : ∃ θ : {f : Fin n → Idx n // Function.Injective f} → Alt n,
    ∀ ψ : Alt n, ∑ f, ψ (fr f.1) • θ f = ψ := by
  classical
  let e : Alt n →ₗ[ℝ] ({f : Fin n → Idx n // Function.Injective f} → ℝ) :=
    LinearMap.pi fun f => (ContinuousAlternatingMap.apply ℝ (E n) ℝ (fr f.1)).toLinearMap
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ψ h =>
    fr_sep ψ fun f => congrFun h f)
  refine ⟨fun f => g (Pi.single f 1), fun ψ => ?_⟩
  have h1 : g (e ψ) = ψ := LinearMap.congr_fun hg ψ
  conv_rhs => rw [← h1, LinearMap.pi_apply_eq_sum_univ g (e ψ)]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  change g (Pi.single f 1) = g _
  congr 1
  funext j
  simp [Pi.single_apply, eq_comm]

lemma clm_tangent (hn : 1 ≤ n) (L : C(T n, Alt n) →L[ℝ] ℝ) : IsTangent fun φ => L φ := by
  obtain ⟨θ, hθ⟩ := dual_basis (n := n)
  let l : {f : Fin n → Idx n // Function.Injective f} → C(T n, ℝ) →L[ℝ] ℝ := fun f =>
    L.comp (((1 : ℝ →L[ℝ] ℝ).smulRight (θ f)).compLeftContinuous ℝ (T n))
  have h : (fun φ => L φ) = fun φ => ∑ f, l f (ev (fr f.1) φ) := by
    funext φ
    change L φ = ∑ f, L (((1 : ℝ →L[ℝ] ℝ).smulRight (θ f)).compLeftContinuous ℝ (T n)
      (ev (fr f.1) φ))
    rw [← map_sum]
    congr 1
    ext1 x
    rw [ContinuousMap.sum_apply]
    exact (hθ (φ x)).symm
  rw [h]
  exact tangent_sum _ _ fun f _ => tangent_ev hn (l f) (fr_orth f.2)

lemma act_tangent (hn : 1 ≤ n) (J : C(T n, Alt n →L[ℝ] Alt n)) {L : C(T n, Alt n) → ℝ}
    (h : IsTangent L) : IsTangent fun φ => L (act J φ) := by
  obtain ⟨L', hL⟩ := tangent_clm h
  let a : C(T n, Alt n) →ₗ[ℝ] C(T n, Alt n) :=
    { toFun := act J
      map_add' := fun φ χ => ContinuousMap.ext fun x => (J x).map_add (φ x) (χ x)
      map_smul' := fun r φ => ContinuousMap.ext fun x => (J x).map_smul r (φ x) }
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖J x‖ ≤ C := by
    have hc : Continuous fun x => ‖J x‖ := 
      Continuous.norm (E := Alt n →L[ℝ] Alt n) (f := fun x => J x) J.continuous
    obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
    exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (J 0)) (hC 0)
  have hb : ∀ φ, ‖a φ‖ ≤ C * ‖φ‖ := by
    intro φ
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    refine ((J x).le_opNorm _).trans ?_
    exact mul_le_mul (hC x) (φ.norm_coe_le_norm x) (norm_nonneg _) hC0
  have hac : Continuous a := AddMonoidHomClass.continuous_of_bound a C hb
  let A : C(T n, Alt n) →L[ℝ] C(T n, Alt n) := ⟨a, hac⟩
  have := clm_tangent hn (L'.comp A)
  convert! this using 2 with φ
  exact hL _

end OMA.P_mo_239857

open OMA.P_mo_239857 in
theorem OMA.solution : type_of% @OMA.S_mo_239857.main := by
  intro n hn
  refine ⟨fun L => ⟨tangent_clm, ?_⟩, fun J L => act_tangent hn J, ?_⟩
  · rintro ⟨L', h⟩
    have : L = fun φ => L' φ := funext h
    rw [this]
    exact clm_tangent hn L'
  · intro g hg hp
    let J : C(T n, Alt n →L[ℝ] Alt n) := ⟨fun x => star (g x), star_cont g hg hp⟩
    have hJ : ∀ x, Hs (g x) (J x) := fun x b hb ψ => star_frame (g x) b hb ψ
    have hsq : ∀ x ψ, J x (J x ψ) = (-1 : ℝ) ^ n • ψ := fun x ψ => hs_sq hn (hp x) (hJ x) ψ
    refine ⟨J, fun x b hb ψ => hJ x b hb ψ, ?_, hsq, ?_, ?_⟩
    · intro J' hJ'
      ext1 x
      refine ContinuousLinearMap.ext fun ψ => ?_
      exact hs_unique hn (hp x) (J := J' x) (J' := J x) (hJ' x) (hJ x) ψ
    · intro c hc x b hb ψ
      exact hs_conf (hJ x) (hc x) b hb ψ
    · ext L
      constructor
      · rintro ⟨M, hM, rfl⟩
        exact act_tangent hn J hM
      · intro hL
        obtain ⟨L', hL'⟩ := tangent_clm hL
        have hM : IsTangent fun φ => (-1 : ℝ) ^ n * L (act J φ) := by
          obtain ⟨M, hM⟩ := tangent_clm (act_tangent hn J hL)
          have := clm_tangent hn ((-1 : ℝ) ^ n • M)
          convert! this using 2 with φ
          rw [hM]
          rfl
        refine ⟨_, hM, funext fun φ => ?_⟩
        have h1 : act J (act J φ) = (-1 : ℝ) ^ n • φ := ContinuousMap.ext fun x => hsq x (φ x)
        change (-1 : ℝ) ^ n * L (act J (act J φ)) = L φ
        rw [h1, hL', hL', map_smul, smul_eq_mul, ← mul_assoc, ← mul_pow]
        norm_num
