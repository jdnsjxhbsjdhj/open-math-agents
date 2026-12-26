import OMAStatements.S_mo_499644
-- Credit: @pankajarm

open OMA.S_mo_499644
open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace ExteriorOrbits

abbrev V (n : ℕ) := Fin n → ℝ
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev G (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℝ
abbrev X (n k : ℕ) := WedgeIndex n k → ℝ

variable {n k : ℕ}

-- We extend the action to arbitrary matrices to differentiate it at the identity.
def minorMat (k : ℕ) (a : M n) : Matrix (WedgeIndex n k) (WedgeIndex n k) ℝ :=
  Matrix.of fun I J => (a.submatrix (indices I) (indices J)).det

def rho (a : M n) (x : X n k) : X n k := minorMat k a *ᵥ x

lemma act_eq (g : G n) (x : X n k) : act g x = rho (g : M n) x := rfl

def vb (n : ℕ) := Pi.basisFun ℝ (Fin n)

def wb (n k : ℕ) : Module.Basis (WedgeIndex n k) ℝ (⋀[ℝ]^k (V n)) :=
  (vb n).exteriorPower k

lemma wb_apply (I : WedgeIndex n k) :
    wb n k I = exteriorPower.ιMulti ℝ k (vb n ∘ indices I) :=
  exteriorPower.basis_apply ℝ k (vb n) (show Set.powersetCard (Fin n) k from I)

-- The dual exterior basis computes the transpose of the desired minor.
set_option maxHeartbeats 600000 in
lemma minorMat_eq (k : ℕ) (a : M n) :
    minorMat k a = LinearMap.toMatrix (wb n k) (wb n k)
      (exteriorPower.map k (Matrix.toLin' a)) := by
  ext I J
  rw [LinearMap.toMatrix_apply, wb_apply, exteriorPower.map_apply_ιMulti]
  change _ = ((vb n).exteriorPower k).repr _
    (show Set.powersetCard (Fin n) k from I)
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  change (a.submatrix (indices I) (indices J)).det = _
  rw [← Matrix.det_transpose (a.submatrix (indices I) (indices J))]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Module.Basis.coord_apply, Function.comp_apply, vb, Pi.basisFun_repr,
    Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one] <;> rfl

lemma minorMat_mul (k : ℕ) (a b : M n) :
    minorMat k (a * b) = minorMat k a * minorMat k b := by
  rw [minorMat_eq, minorMat_eq, minorMat_eq, Matrix.toLin'_mul, exteriorPower.map_comp,
    LinearMap.toMatrix_comp (wb n k) (wb n k) (wb n k)]

lemma minorMat_one (n k : ℕ) : minorMat k (1 : M n) = 1 := by
  rw [minorMat_eq, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

lemma minorMat_transpose (k : ℕ) (a : M n) : minorMat k aᵀ = (minorMat k a)ᵀ := by
  ext I J
  exact Matrix.det_transpose (a.submatrix (indices J) (indices I))

lemma rho_mul (a b : M n) (x : X n k) : rho (a * b) x = rho a (rho b x) := by
  simp only [rho, minorMat_mul, Matrix.mulVec_mulVec]

@[simp] lemma rho_one (x : X n k) : rho 1 x = x := by
  rw [rho, minorMat_one, Matrix.one_mulVec]

lemma rho_adjoint (a : M n) (x y : X n k) :
    rho a x ⬝ᵥ y = x ⬝ᵥ rho aᵀ y := by
  rw [rho, rho, minorMat_transpose, Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.dotProduct_mulVec, dotProduct_comm]

lemma rho_scalar (t : ℝ) (x : X n k) : rho (t • (1 : M n)) x = t ^ k • x := by
  have h : minorMat k (t • (1 : M n)) = t ^ k • minorMat k (1 : M n) := by
    ext I J
    change (t • (1 : M n).submatrix (indices I) (indices J)).det =
      t ^ k * ((1 : M n).submatrix (indices I) (indices J)).det
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [rho, h, Matrix.smul_mulVec, minorMat_one, Matrix.one_mulVec]

lemma rho_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → M n} {x : E → X n k} (ha : ContDiff ℝ 1 a) (hx : ContDiff ℝ 1 x) :
    ContDiff ℝ 1 fun t => rho (a t) (x t) := by
  have he (i j : Fin n) : ContDiff ℝ 1 fun t => a t i j :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp ha
  apply contDiff_pi.mpr
  intro I
  simp only [rho, Matrix.mulVec, dotProduct, minorMat, Matrix.of_apply, Matrix.det_apply',
    Matrix.submatrix_apply]
  refine ContDiff.sum fun J _ => ContDiff.mul ?_ (contDiff_pi.mp hx J)
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => he _ _)

lemma rho_cont (a : M n) : Continuous (rho (k := k) a) :=
  (rho_contDiff (a := fun _ : X n k => a) (x := id) contDiff_const contDiff_id).continuous

lemma rho_cont_arg (x : X n k) : Continuous (fun a : M n => rho a x) :=
  (rho_contDiff (a := id) (x := fun _ : M n => x) contDiff_id contDiff_const).continuous

lemma self_mem (x : X n k) : x ∈ orbit x :=
  ⟨1, (rho_one x).symm⟩

lemma mem_of_unit {a : M n} (ha : IsUnit a) (x : X n k) : rho a x ∈ orbit x := by
  obtain ⟨g, rfl⟩ := ha
  exact ⟨g, rfl⟩

lemma orbit_subset {x y : X n k} (h : y ∈ orbit x) : orbit y ⊆ orbit x := by
  obtain ⟨g, rfl⟩ := h
  rintro _ ⟨f, rfl⟩
  exact ⟨f * g, (rho_mul (f : M n) (g : M n) x).symm⟩

lemma orbit_eq {x y : X n k} (h : y ∈ orbit x) : orbit y = orbit x := by
  refine Set.Subset.antisymm (orbit_subset h) (orbit_subset ?_)
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [act_eq, act_eq, ← rho_mul, Units.inv_mul, rho_one]

-- Pairs of mutually inverse matrices form a closed set.
lemma orbit_sigma (x : X n k) : IsSigmaCompact (orbit x) := by
  let S : Set (M n × M n) := {p | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}
  have hc : IsClosed S :=
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  haveI : SigmaCompactSpace (M n × M n) := by
    change SigmaCompactSpace ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ))
    infer_instance
  have hs : IsSigmaCompact S :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr hc.sigmaCompactSpace
  have he : orbit x = (fun p : M n × M n => rho p.1 x) '' S := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨(g.val, g.inv), ⟨g.val_inv, g.inv_val⟩, rfl⟩
    · rintro ⟨p, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨⟨p.1, p.2, h₁, h₂⟩, rfl⟩
  rw [he]
  exact hs.image ((rho_cont_arg x).comp continuous_fst)

lemma open_of_interior {x : X n k} (h : (interior (orbit x)).Nonempty) :
    IsOpen (orbit x) := by
  obtain ⟨y, hy⟩ := h
  have he := orbit_eq (interior_subset hy)
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  rw [← he] at hz
  obtain ⟨g, rfl⟩ := hz
  have hm : rho ((g⁻¹ : G n) : M n) (act g y) = y := by
    rw [act_eq, ← rho_mul, Units.inv_mul, rho_one]
  have hv := (rho_cont ((g⁻¹ : G n) : M n) (k := k)).continuousAt
    (x := act g y)
  rw [ContinuousAt, hm] at hv
  have hw : ∀ᶠ w in 𝓝 (act g y), rho ((g⁻¹ : G n) : M n) w ∈ orbit x :=
    hv (mem_interior_iff_mem_nhds.mp hy)
  filter_upwards [hw] with w hw'
  rw [← orbit_eq hw', orbit_eq (mem_of_unit (g⁻¹).isUnit w)]
  exact self_mem w

lemma finite_to_open (hf : (Set.range (orbit (n := n) (k := k))).Finite) :
    ∃ x : X n k, IsOpen (orbit x) := by
  let R := Set.range (orbit (n := n) (k := k))
  haveI : Countable R := hf.countable.to_subtype
  have hs : ∀ s : R, IsSigmaCompact s.val := by
    rintro ⟨_, x, rfl⟩
    exact orbit_sigma x
  unfold IsSigmaCompact at hs
  choose K hc hu using hs
  have hcover : (⋃ p : R × ℕ, K p.1 p.2) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    let s : R := ⟨orbit x, x, rfl⟩
    have hx : x ∈ ⋃ m, K s m := by rw [hu]; exact self_mem x
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨(s,m), hm⟩
  obtain ⟨⟨s,m⟩, hi⟩ := nonempty_interior_of_iUnion_of_closed
    (fun p : R × ℕ => (hc p.1 p.2).isClosed) hcover
  have hsub : K s m ⊆ s.val := (Set.subset_iUnion (K s) m).trans (hu s).le
  obtain ⟨x, hx⟩ := s.property
  exact ⟨x, open_of_interior (hi.mono (interior_mono (hsub.trans hx.ge)))⟩

-- An open orbit has full Hausdorff dimension.
lemma choose_bound {x : X n k} (h : IsOpen (orbit x)) : n.choose k ≤ n ^ 2 := by
  have hd : ContDiff ℝ 1 (fun a : M n => rho a x) :=
    rho_contDiff contDiff_id contDiff_const
  have hs : orbit x ⊆ Set.range (fun a : M n => rho a x) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g.val, rfl⟩
  have hu : (interior (orbit x)).Nonempty := by
    rw [h.interior_eq]
    exact ⟨x, self_mem x⟩
  have he := (dimH_mono hs).trans hd.dimH_range_le
  rw [Real.dimH_of_nonempty_interior hu, Module.finrank_matrix,
    Module.finrank_self, Module.finrank_pi] at he
  simp only [WedgeIndex, Fintype.card_finset_len, Fintype.card_fin, mul_one] at he
  rw [sq]
  exact Nat.cast_le.mp he

lemma choose_mono_half {a b n : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction hab using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih =>
    have h : i < n / 2 := by omega
    exact (Nat.choose_le_succ_of_lt_half_left h).trans ih

lemma choose_three_lt {n : ℕ} (hn : 9 ≤ n) : n ^ 2 < n.choose 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have he := Nat.descFactorial_eq_factorial_mul_choose (9 + m) 3
  have h₁ : 9 + m - 2 = 7 + m := by omega
  have h₂ : 9 + m - 1 = 8 + m := by omega
  change (9 + m - 2) * ((9 + m - 1) * ((9 + m - 0) * 1)) =
    6 * (9 + m).choose 3 at he
  rw [h₁, h₂, Nat.sub_zero, Nat.mul_one] at he
  nlinarith only [he, Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

lemma small_degrees (hkn : k ≤ n) (h : n.choose k ≤ n ^ 2) :
    k ≤ 2 ∨ n - k ≤ 2 ∨ ((k = 3 ∨ n - k = 3) ∧ n < 9) := by
  by_cases hk : k ≤ 2
  · exact Or.inl hk
  by_cases hl : n - k ≤ 2
  · exact Or.inr (Or.inl hl)
  have hs : n.choose 3 ≤ n.choose k := by
    by_cases hp : k ≤ n / 2
    · exact choose_mono_half (by omega) hp
    rw [← Nat.choose_symm hkn]
    exact choose_mono_half (by omega) (by omega)
  have hn : n < 9 := lt_of_not_ge fun h9 => (choose_three_lt h9).not_ge (hs.trans h)
  by_cases hp : k = 3 ∨ n - k = 3
  · exact Or.inr (Or.inr ⟨hp, hn⟩)
  have hn' : n = 8 := by omega
  have hk' : k = 4 := by omega
  subst n k
  exact ((show ¬ (8 : ℕ).choose 4 ≤ 8 ^ 2 by decide) h).elim

-- On the full exterior algebra, declare the increasing basis monomials orthonormal.
abbrev F (n : ℕ) := ExteriorAlgebra ℝ (V n)
abbrev Sheet (n : ℕ) := Finset (Fin n)

def eb (n : ℕ) : Module.Basis (Sheet n) ℝ (F n) := (vb n).ExteriorAlgebra

lemma eb_wb (I : WedgeIndex n k) : eb n I.val = (wb n k I : F n) :=
  ExteriorAlgebra.basis_eq_coe_basis (vb n) (show Set.powersetCard (Fin n) k from I)

def ip (x y : F n) : ℝ := (eb n).equivFun x ⬝ᵥ (eb n).equivFun y

lemma ip_sym (x y : F n) : ip x y = ip y x := dotProduct_comm _ _

lemma ip_self_nonneg (x : F n) : 0 ≤ ip x x := by
  unfold ip dotProduct
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma ip_add_left (x y z : F n) : ip (x + y) z = ip x z + ip y z := by
  simp only [ip, map_add, add_dotProduct]

lemma ip_add_right (x y z : F n) : ip x (y + z) = ip x y + ip x z := by
  simp only [ip, map_add, dotProduct_add]

lemma ip_sub_right (x y z : F n) : ip x (y - z) = ip x y - ip x z := by
  simp only [ip, map_sub, dotProduct_sub]

lemma ip_smul_left (t : ℝ) (x y : F n) : ip (t • x) y = t * ip x y := by
  simp only [ip, map_smul, smul_dotProduct, smul_eq_mul]

lemma ip_smul_right (t : ℝ) (x y : F n) : ip x (t • y) = t * ip x y := by
  simp only [ip, map_smul, dotProduct_smul, smul_eq_mul]

@[simp] lemma ip_neg_left (x y : F n) : ip (-x) y = -ip x y := by
  simp only [ip, map_neg, neg_dotProduct]

@[simp] lemma ip_neg_right (x y : F n) : ip x (-y) = -ip x y := by
  simp only [ip, map_neg, dotProduct_neg]

@[simp] lemma ip_zero_left (x : F n) : ip 0 x = 0 := by rw [ip, map_zero, zero_dotProduct]

@[simp] lemma ip_zero_right (x : F n) : ip x 0 = 0 := by rw [ip, map_zero, dotProduct_zero]

lemma ip_sum_left {ι : Type} [Fintype ι] (f : ι → F n) (x : F n) :
    ip (∑ i, f i) x = ∑ i, ip (f i) x := by
  simp only [ip, map_sum, sum_dotProduct]

lemma ip_sum_right {ι : Type} [Fintype ι] (x : F n) (f : ι → F n) :
    ip x (∑ i, f i) = ∑ i, ip x (f i) := by
  simp only [ip, map_sum, dotProduct_sum]

lemma ip_eb (s t : Sheet n) : ip (eb n s) (eb n t) = if s = t then 1 else 0 := by
  simp only [ip, dotProduct, Module.Basis.equivFun_self, ite_mul, one_mul, zero_mul]
  simp [eq_comm]

def inc (x : X n k) : F n := ∑ I, x I • eb n I.val

lemma inc_add (x y : X n k) : inc (x + y) = inc x + inc y := by
  simp only [inc, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma inc_smul (t : ℝ) (x : X n k) : inc (t • x) = t • inc x := by
  simp only [inc, Pi.smul_apply, smul_smul, smul_eq_mul, Finset.smul_sum]

lemma ip_inc_eb (x : X n k) (I : WedgeIndex n k) : ip (inc x) (eb n I.val) = x I := by
  rw [inc, ip_sum_left]
  simp only [ip_smul_left, ip_eb, Subtype.val_inj, mul_boole,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma ip_inc (x y : X n k) : ip (inc x) (inc y) = x ⬝ᵥ y := by
  change ip (inc x) (∑ I, y I • eb n I.val) = x ⬝ᵥ y
  rw [ip_sum_right, dotProduct_comm]
  simp only [ip_smul_right, ip_inc_eb, dotProduct]

lemma inc_wb (x : X n k) : inc x = ((wb n k).equivFun.symm x : F n) := by
  rw [Module.Basis.equivFun_symm_apply]
  change _ = (⋀[ℝ]^k (V n)).subtype (∑ I, x I • wb n k I)
  simp only [inc, eb_wb, map_sum, map_smul, Submodule.subtype_apply]

lemma map_wb (a : M n) (z : ⋀[ℝ]^k (V n)) :
    ExteriorAlgebra.map (Matrix.toLin' a) (z : F n) =
      (exteriorPower.map k (Matrix.toLin' a) z : F n) := by
  let f := (ExteriorAlgebra.map (Matrix.toLin' a)).toLinearMap
  let j := (⋀[ℝ]^k (V n)).subtype
  have h : f.comp j = j.comp (exteriorPower.map k (Matrix.toLin' a)) := by
    refine (wb n k).ext fun I => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, wb_apply, exteriorPower.map_apply_ιMulti]
    exact ExteriorAlgebra.map_apply_ιMulti (Matrix.toLin' a) (vb n ∘ indices I)
  exact LinearMap.congr_fun h z

lemma inc_rho (a : M n) (x : X n k) :
    inc (rho a x) = ExteriorAlgebra.map (Matrix.toLin' a) (inc x) := by
  rw [inc_wb, inc_wb, map_wb]
  let b := wb n k
  let f := exteriorPower.map k (Matrix.toLin' a)
  have h : rho a x = b.equivFun (f (b.equivFun.symm x)) := by
    rw [rho, minorMat_eq]
    have e := LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm x)
    change LinearMap.toMatrix b b f *ᵥ b.equivFun (b.equivFun.symm x) =
      b.equivFun (f (b.equivFun.symm x)) at e
    rwa [LinearEquiv.apply_symm_apply] at e
  change (b.equivFun.symm (rho a x) : F n) = (f (b.equivFun.symm x) : F n)
  rw [h, LinearEquiv.symm_apply_apply]

def create (i : Fin n) : F n →ₗ[ℝ] F n :=
  LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ (vb n i))

def eraseOp (i : Fin n) : F n →ₗ[ℝ] F n :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (V n))) ((vb n).coord i)

lemma create_apply (i : Fin n) (x : F n) :
    create i x = ExteriorAlgebra.ι ℝ (vb n i) * x := rfl

lemma erase_mul (i : Fin n) (v : V n) (x : F n) :
    eraseOp i (ExteriorAlgebra.ι ℝ v * x) =
      v i • x - ExteriorAlgebra.ι ℝ v * eraseOp i x := by
  unfold eraseOp
  rw [CliffordAlgebra.contractLeft_ι_mul, Module.Basis.coord_apply, vb, Pi.basisFun_repr]

lemma erase_create (i j : Fin n) (x : F n) :
    eraseOp i (create j x) = (if i = j then x else 0) - create j (eraseOp i x) := by
  rw [create_apply, erase_mul, create_apply]
  simp [vb, Pi.basisFun_apply, Pi.single_apply, ite_smul]

lemma create_create (i j : Fin n) (x : F n) :
    create i (create j x) = -create j (create i x) := by
  simp only [create_apply, ← mul_assoc]
  rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ)
    (vb n i) (vb n j)), neg_mul]

lemma erase_erase (i j : Fin n) (x : F n) :
    eraseOp i (eraseOp j x) = -eraseOp j (eraseOp i x) :=
  CliffordAlgebra.contractLeft_comm _ _ _

lemma eb_singleton (i : Fin n) :
    eb n {i} = ExteriorAlgebra.ι ℝ (vb n i) := by
  let I : WedgeIndex n 1 := ⟨{i}, Finset.card_singleton _⟩
  have hi : indices I 0 = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem I.val I.property 0)
  change eb n I.val = _
  rw [eb_wb, wb_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one, Function.comp_apply, hi]

lemma erase_multi_zero (i : Fin n) (v : Fin k → V n) (h : ∀ j, v j i = 0) :
    eraseOp i (ExteriorAlgebra.ιMulti ℝ k v) = 0 := by
  induction k with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    exact CliffordAlgebra.contractLeft_one _ _
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, erase_mul, h, zero_smul,
      ih (Matrix.vecTail v) (fun j => h j.succ), mul_zero, sub_zero]

lemma erase_eb_notMem {s : Sheet n} {i : Fin n} (h : i ∉ s) :
    eraseOp i (eb n s) = 0 := by
  let I : WedgeIndex n s.card := ⟨s, rfl⟩
  change eraseOp i (eb n I.val) = 0
  rw [eb_wb, wb_apply, exteriorPower.ιMulti_apply_coe]
  apply erase_multi_zero
  intro j
  have hj : indices I j ∈ s := Finset.orderEmbOfFin_mem I.val I.property j
  have hn : i ≠ indices I j := fun e => h (e.symm ▸ hj)
  simp [vb, Pi.basisFun_apply, Pi.single_apply, hn]

lemma create_eb_mem {s : Sheet n} {i : Fin n} (h : i ∈ s) :
    create i (eb n s) = 0 := by
  rw [create_apply, ← eb_singleton]
  let p : Set.powersetCard (Fin n) 1 := Set.powersetCard.ofCard (Finset.card_singleton i)
  let q : Set.powersetCard (Fin n) s.card := Set.powersetCard.ofCard (s := s) rfl
  exact ExteriorAlgebra.basis_mul_of_not_disjoint (vb n) p q
    (fun hd => (Finset.disjoint_singleton_left.mp hd) h)

lemma create_erase_eb (i : Fin n) (s : Sheet n) :
    create i (eraseOp i (eb n s)) = if i ∈ s then eb n s else 0 := by
  by_cases h : i ∈ s
  · have he := erase_create i i (eb n s)
    rw [create_eb_mem h, map_zero, if_pos rfl] at he
    rw [if_pos h]
    exact (sub_eq_zero.mp he.symm).symm
  · rw [if_neg h, erase_eb_notMem h, map_zero]

-- Inserting an absent index and removing it again use the same sign.
lemma toggle {s : Sheet n} {i : Fin n} (h : i ∉ s) :
    ∃ r : ℝ, create i (eb n s) = r • eb n (insert i s) ∧
      eraseOp i (eb n (insert i s)) = r • eb n s := by
  let p : Set.powersetCard (Fin n) 1 := Set.powersetCard.ofCard (Finset.card_singleton i)
  let q : Set.powersetCard (Fin n) s.card := Set.powersetCard.ofCard (s := s) rfl
  have hd : Disjoint p.val q.val := Finset.disjoint_singleton_left.mpr h
  have he := ExteriorAlgebra.basis_mul_of_disjoint (vb n) p q hd
  have hu : (Set.powersetCard.disjUnion hd).val = insert i s := by
    rw [Set.powersetCard.coe_disjUnion]
    dsimp [p, q] at hd ⊢
    rw [Finset.disjUnion_eq_union, Finset.singleton_union]
  change eb n {i} * eb n s =
    (Set.powersetCard.permOfDisjoint hd).sign • eb n (Set.powersetCard.disjUnion hd).val at he
  rw [hu, eb_singleton, ← create_apply] at he
  have ha := erase_create i i (eb n s)
  rw [erase_eb_notMem h, map_zero, sub_zero, if_pos rfl, he] at ha
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hd).sign with e | e
  · rw [e, one_smul] at he ha
    exact ⟨1, by rw [one_smul, he], by rw [one_smul, ha]⟩
  · rw [e, Units.neg_smul, one_smul] at he ha
    rw [map_neg] at ha
    exact ⟨-1, by rw [neg_one_smul, he], by rw [neg_one_smul, ← ha, neg_neg]⟩

lemma adj_eb (i : Fin n) (s t : Sheet n) :
    ip (create i (eb n s)) (eb n t) = ip (eb n s) (eraseOp i (eb n t)) := by
  by_cases ht : i ∈ t
  · obtain ⟨r, hr, hr'⟩ := toggle (Finset.notMem_erase i t)
    rw [Finset.insert_erase ht] at hr hr'
    by_cases hs : s = t.erase i
    · rw [hs, hr, hr', ip_smul_left, ip_smul_right, ip_eb, ip_eb, if_pos rfl, if_pos rfl]
    rw [hr', ip_smul_right, ip_eb, if_neg hs, mul_zero]
    by_cases hi : i ∈ s
    · rw [create_eb_mem hi, ip_zero_left]
    obtain ⟨u, hu, _⟩ := toggle hi
    have hn : insert i s ≠ t := by
      intro e
      exact hs (by rw [← e, Finset.erase_insert hi])
    rw [hu, ip_smul_left, ip_eb, if_neg hn, mul_zero]
  · rw [erase_eb_notMem ht, ip_zero_right]
    by_cases hi : i ∈ s
    · rw [create_eb_mem hi, ip_zero_left]
    obtain ⟨u, hu, _⟩ := toggle hi
    have hn : insert i s ≠ t := fun e => ht (e ▸ Finset.mem_insert_self i s)
    rw [hu, ip_smul_left, ip_eb, if_neg hn, mul_zero]

lemma create_adj (i : Fin n) (x y : F n) : ip (create i x) y = ip x (eraseOp i y) := by
  rw [← (eb n).sum_repr x, ← (eb n).sum_repr y]
  simp only [map_sum, map_smul, ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right, adj_eb]

-- Both choices of lowering operator obey the same relations.
-- Swapping contraction and exterior multiplication exchanges degrees k and n - k.
structure Ladder (n : ℕ) where
  a : Fin n → F n →ₗ[ℝ] F n
  c : Fin n → F n →ₗ[ℝ] F n
  aa : ∀ i j x, a i (a j x) = -a j (a i x)
  ac : ∀ i j x, a i (c j x) = (if i = j then x else 0) - c j (a i x)
  adj : ∀ i x y, ip (c i x) y = ip x (a i y)

def down (n : ℕ) : Ladder n :=
  ⟨eraseOp, create, erase_erase, erase_create, create_adj⟩

def up (n : ℕ) : Ladder n where
  a := create
  c := eraseOp
  aa := create_create
  ac i j x := by
    rw [erase_create]
    by_cases h : i = j
    · subst j
      simp
    simp [h, Ne.symm h]
  adj i x y := by rw [ip_sym, ← create_adj, ip_sym]

namespace Ladder

variable (L : Ladder n)

def number : F n →ₗ[ℝ] F n := ∑ i, (L.c i).comp (L.a i)

lemma number_apply (x : F n) : L.number x = ∑ i, L.c i (L.a i x) := by
  simp only [number, LinearMap.sum_apply, LinearMap.comp_apply]

def deg (r : ℕ) (x : F n) : Prop := L.number x = (r : ℝ) • x

def simpleVacuum : Prop :=
  ∃ v : F n, ∀ x : F n, L.deg 0 x → ∃ t : ℝ, x = t • v

lemma deg_lower {r : ℕ} {x : F n} (hx : L.deg (r + 1) x) (i : Fin n) :
    L.deg r (L.a i x) := by
  have h (j : Fin n) : L.c j (L.a j (L.a i x)) =
      L.a i (L.c j (L.a j x)) - (if i = j then L.a i x else 0) := by
    rw [L.aa j i, map_neg, L.ac]
    by_cases he : i = j
    · subst j
      simp
    simp [he]
  unfold deg at *
  rw [number_apply] at hx
  rw [number_apply]
  simp only [h, Finset.sum_sub_distrib, ← map_sum, hx, map_smul, Nat.cast_add, Nat.cast_one]
  simp [add_smul]

lemma deg_ip {r : ℕ} {x : F n} (hx : L.deg r x) (y : F n) :
    ∑ i, ip (L.a i x) (L.a i y) = (r : ℝ) * ip x y := by
  unfold deg at hx
  rw [← ip_smul_left, ← hx, number_apply, ip_sum_left]
  simp only [L.adj]

lemma vac_swap (hv : L.simpleVacuum) {x y z w : F n}
    (hx : L.deg 0 x) (hy : L.deg 0 y) (hz : L.deg 0 z) (hw : L.deg 0 w) :
    ip x y * ip z w = ip x w * ip z y := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨s, rfl⟩ := hv x hx
  obtain ⟨t, rfl⟩ := hv y hy
  obtain ⟨u, rfl⟩ := hv z hz
  obtain ⟨b, rfl⟩ := hv w hw
  simp only [ip_smul_left, ip_smul_right]
  ring

lemma number_down (s : Sheet n) : (down n).number (eb n s) = (s.card : ℝ) • eb n s := by
  rw [number_apply]
  change ∑ i, create i (eraseOp i (eb n s)) = _
  simp only [create_erase_eb]
  rw [Fintype.sum_ite_mem s (fun _ => eb n s), Finset.sum_const, Nat.cast_smul_eq_nsmul]

lemma number_up (x : F n) : (up n).number x = (n : ℝ) • x - (down n).number x := by
  rw [number_apply, number_apply]
  change (∑ i, eraseOp i (create i x)) = _ - ∑ i, create i (eraseOp i x)
  simp [erase_create, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]

lemma deg_down (x : X n k) : (down n).deg k (inc x) := by
  unfold deg inc
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, number_down, I.property, smul_comm]

lemma deg_up (hk : k ≤ n) (x : X n k) : (up n).deg (n - k) (inc x) := by
  unfold deg
  rw [number_up, show (down n).number (inc x) = _ from deg_down x,
    Nat.cast_sub hk, sub_smul]

lemma extreme_line {r : ℕ} (s : Sheet n) (hu : ∀ t : Sheet n, t.card = r → t = s)
    (x : F n) (hx : (down n).deg r x) : ∃ c : ℝ, x = c • eb n s := by
  have h (t : Sheet n) : ip ((down n).number x) (eb n t) =
      ip x ((down n).number (eb n t)) := by
    simp only [number_apply, ip_sum_left, ip_sum_right, (down n).adj]
    exact Finset.sum_congr rfl fun i _ => by rw [ip_sym x, (down n).adj, ip_sym]
  unfold deg at hx
  refine ⟨(eb n).repr x s, ?_⟩
  conv_lhs => rw [← (eb n).sum_repr x]
  apply Finset.sum_eq_single_of_mem s (Finset.mem_univ _)
  intro t _ ht
  specialize h t
  rw [hx, number_down, ip_smul_left, ip_smul_right] at h
  have hne : (r : ℝ) ≠ (t.card : ℝ) := by
    exact_mod_cast (show r ≠ t.card from fun e => ht (hu t e.symm))
  have hz : ip x (eb n t) = 0 := (mul_eq_mul_right_iff.mp h).resolve_left hne
  have hrepr : (eb n).repr x t = 0 := by
    change (eb n).equivFun x t = 0
    simpa only [ip, dotProduct, Module.Basis.equivFun_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] using hz
  rw [hrepr, zero_smul]

lemma vac_down (n : ℕ) : (down n).simpleVacuum :=
  ⟨eb n ∅, fun x hx => extreme_line ∅ (fun _ ht => Finset.card_eq_zero.mp ht) x hx⟩

lemma vac_up (n : ℕ) : (up n).simpleVacuum := by
  refine ⟨eb n Finset.univ, fun x hx => extreme_line (r := n) Finset.univ ?_ x ?_⟩
  · intro t ht
    exact Finset.eq_univ_of_card t (by rw [Fintype.card_fin, ht])
  · unfold deg at *
    rw [number_up, Nat.cast_zero, zero_smul, sub_eq_zero] at hx
    exact hx.symm

-- Four slots keep the two copies of each vector independent in the expansion.
abbrev Quad (n : ℕ) := F n →ₗ[ℝ] F n →ₗ[ℝ] F n →ₗ[ℝ] F n →ₗ[ℝ] ℝ

-- Instance synthesis for the deeply nested `LinearMap` type fails on its own;
-- these two instances reconstruct the additive group structure step by step.
instance quad_tri_addCommGroup (n : ℕ) : AddCommGroup (F n →ₗ[ℝ] F n →ₗ[ℝ] F n →ₗ[ℝ] ℝ) :=
  LinearMap.addCommGroup (R₁ := ℝ) (R₂ := ℝ) (M := F n)
    (N₂ := F n →ₗ[ℝ] F n →ₗ[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)

instance quad_addCommGroup (n : ℕ) : AddCommGroup (Quad n) :=
  LinearMap.addCommGroup (R₁ := ℝ) (R₂ := ℝ) (M := F n)
    (N₂ := F n →ₗ[ℝ] F n →ₗ[ℝ] F n →ₗ[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)

def pairMap (n : ℕ) : F n →ₗ[ℝ] F n →ₗ[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ).compl₁₂ (eb n).equivFun.toLinearMap (eb n).equivFun.toLinearMap

def base (n : ℕ) : Quad n :=
  (pairMap n).compr₂ ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (pairMap n))

lemma base_apply (x y z w : F n) : base n x y z w = ip x y * ip z w := rfl

def pull {A B : Type} [AddCommMonoid A] [AddCommMonoid B] [Module ℝ A] [Module ℝ B]
    (s : A →ₗ[ℝ] A) (t : B →ₗ[ℝ] B) : (A →ₗ[ℝ] B) →ₗ[ℝ] (A →ₗ[ℝ] B) where
  toFun f := t.comp (f.comp s)
  map_add' f g := LinearMap.ext fun x => by simp
  map_smul' r f := LinearMap.ext fun x => by simp

def move (a b c d : Fin n → F n →ₗ[ℝ] F n) : Quad n →ₗ[ℝ] Quad n :=
  ∑ i, pull (a i) (pull (b i) (pull (c i) (pull (d i) (LinearMap.id : ℝ →ₗ[ℝ] ℝ))))

lemma move_apply (a b c d : Fin n → F n →ₗ[ℝ] F n) (f : Quad n) (x y z w : F n) :
    move a b c d f x y z w = ∑ i, f (a i x) (b i y) (c i z) (d i w) := by
  simp only [move, LinearMap.sum_apply] <;> rfl

def stay (_ : Fin n) : F n →ₗ[ℝ] F n := LinearMap.id

def P : Quad n →ₗ[ℝ] Quad n := move L.a stay stay L.a
def Q : Quad n →ₗ[ℝ] Quad n := move stay L.a L.a stay
def D : Quad n →ₗ[ℝ] Quad n := move L.a L.a stay stay
def U : Quad n →ₗ[ℝ] Quad n := move L.a stay L.c stay
def W : Quad n →ₗ[ℝ] Quad n := move stay L.a stay L.c

lemma P_apply (f : Quad n) (x y z w : F n) :
    L.P f x y z w = ∑ i, f (L.a i x) y z (L.a i w) :=
  move_apply L.a stay stay L.a f x y z w

lemma Q_apply (f : Quad n) (x y z w : F n) :
    L.Q f x y z w = ∑ i, f x (L.a i y) (L.a i z) w :=
  move_apply stay L.a L.a stay f x y z w

lemma D_apply (f : Quad n) (x y z w : F n) :
    L.D f x y z w = ∑ i, f (L.a i x) (L.a i y) z w :=
  move_apply L.a L.a stay stay f x y z w

lemma U_apply (f : Quad n) (x y z w : F n) :
    L.U f x y z w = ∑ i, f (L.a i x) y (L.c i z) w :=
  move_apply L.a stay L.c stay f x y z w

lemma W_apply (f : Quad n) (x y z w : F n) :
    L.W f x y z w = ∑ i, f x (L.a i y) z (L.c i w) :=
  move_apply stay L.a stay L.c f x y z w

lemma WU (f : Quad n) : L.W (L.U f) = L.U (L.W f) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  simp only [W_apply, U_apply]
  rw [Finset.sum_comm]

lemma UP (f : Quad n) : L.U (L.P f) = -L.P (L.U f) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  change L.U (L.P f) x y z w = -(L.P (L.U f) x y z w)
  simp only [U_apply, P_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [L.aa j i]
  simp only [map_neg]
  rfl

lemma UD (f : Quad n) : L.U (L.D f) = -L.D (L.U f) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  change L.U (L.D f) x y z w = -(L.D (L.U f) x y z w)
  simp only [U_apply, D_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [L.aa j i]
  simp only [map_neg]
  rfl

lemma DP (f : Quad n) : L.D (L.P f) = -L.P (L.D f) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  change L.D (L.P f) x y z w = -(L.P (L.D f) x y z w)
  simp only [D_apply, P_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [L.aa j i]
  simp only [map_neg]
  rfl

lemma DQ (f : Quad n) : L.D (L.Q f) = -L.Q (L.D f) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  change L.D (L.Q f) x y z w = -(L.Q (L.D f) x y z w)
  simp only [D_apply, Q_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [L.aa j i]
  simp only [map_neg]
  rfl

lemma WQ (f : Quad n) : L.W (L.Q f) = -L.Q (L.W f) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  change L.W (L.Q f) x y z w = -(L.Q (L.W f) x y z w)
  simp only [W_apply, Q_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [L.aa j i]
  simp only [map_neg]
  rfl

lemma UQ (f : Quad n) : L.U (L.Q f) = L.D f - L.Q (L.U f) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  change L.U (L.Q f) x y z w = L.D f x y z w - L.Q (L.U f) x y z w
  have h (i j : Fin n) :
      f (L.a i x) (L.a j y) (L.a j (L.c i z)) w =
        (if j = i then f (L.a i x) (L.a j y) z w else 0) -
          f (L.a i x) (L.a j y) (L.c i (L.a j z)) w := by
    rw [L.ac, map_sub]
    by_cases hij : j = i <;> simpa [hij]
  simp only [U_apply, Q_apply, D_apply, h,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact congrArg (fun v : ℝ => (∑ i, f (L.a i x) (L.a i y) z w) - v) Finset.sum_comm

lemma U_base : L.U (base n) = L.P (base n) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  simp only [U_apply, P_apply, base_apply, L.adj]

lemma W_base : L.W (base n) = L.Q (base n) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => LinearMap.ext fun w => ?_
  simp only [W_apply, Q_apply, base_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_sym z, L.adj, ip_sym w]

-- A decomposition of this kind certifies nonnegativity at (x,x,z,z).
def squares (f : Quad n) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (b : ι → F n → F n → ℝ),
    ∀ x y z w, f x y z w = ∑ j ∈ s, b j x z * b j y w

lemma base_squares (n : ℕ) : squares (base n) := by
  refine ⟨Sheet n × Sheet n, Finset.univ, fun p x z =>
    (eb n).equivFun x p.1 * (eb n).equivFun z p.2, ?_⟩
  intro x y z w
  rw [base_apply, ip, ip, dotProduct, dotProduct, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma step_squares {f : Quad n} (hf : squares f) : squares (L.U (L.W f)) := by
  obtain ⟨ι, hι, b, hb⟩ := hf
  refine ⟨ι, hι, fun j x z => ∑ i, b j (L.a i x) (L.c i z), ?_⟩
  intro x y z w
  rw [U_apply]
  simp only [W_apply, hb]
  calc
    _ = ∑ i, ∑ j ∈ hι, ∑ l, b j (L.a i x) (L.c i z) * b j (L.a l y) (L.c l w) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul_sum]

lemma sq_nonneg_diag {f : Quad n} (hf : squares f) (x z : F n) :
    0 ≤ f x x z z := by
  obtain ⟨ι, hι, b, hb⟩ := hf
  rw [hb]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

def triple : Quad n := L.U (L.W (L.U (L.W (L.U (L.W (base n))))))

lemma triple_nonneg (x z : F n) : 0 ≤ L.triple x x z z :=
  sq_nonneg_diag (L.step_squares (L.step_squares (L.step_squares (base_squares n)))) x z

-- Commute all W past U first, then eliminate W and U against the two pairings.
set_option maxHeartbeats 1200000 in
lemma triple_expansion :
    L.triple =
      6 • L.D (L.D (L.D (base n))) -
      18 • L.Q (L.P (L.D (L.D (base n)))) +
      9 • L.Q (L.Q (L.P (L.P (L.D (base n))))) -
      L.Q (L.Q (L.Q (L.P (L.P (L.P (base n)))))) := by
  unfold triple
  simp only [WU]
  simp only [W_base, WQ, UQ, UP, UD, U_base, DQ, DP, map_neg, map_sub]
  abel

lemma D_one {x : F n} (hx : L.deg 1 x) (y z w : F n) :
    L.D (base n) x y z w = base n x y z w := by
  rw [D_apply]
  simp only [base_apply, ← Finset.sum_mul, L.deg_ip hx, Nat.cast_one, one_mul]

lemma DD_two {x : F n} (hx : L.deg 2 x) (y z w : F n) :
    L.D (L.D (base n)) x y z w = 2 * base n x y z w := by
  rw [D_apply]
  have h (i) := L.D_one (L.deg_lower (r := 1) hx i) (L.a i y) z w
  simp only [h, base_apply, ← Finset.sum_mul, L.deg_ip hx, Nat.cast_ofNat, mul_assoc]

lemma DDD_three {x : F n} (hx : L.deg 3 x) (y z w : F n) :
    L.D (L.D (L.D (base n))) x y z w = 6 * base n x y z w := by
  rw [D_apply]
  have h (i) := L.DD_two (L.deg_lower (r := 2) hx i) (L.a i y) z w
  simp only [h, base_apply, ← Finset.mul_sum, ← Finset.sum_mul, L.deg_ip hx, Nat.cast_ofNat]
  ring

lemma QPDD {x : F n} (hx : L.deg 3 x) (y z w : F n) :
    L.Q (L.P (L.D (L.D (base n)))) x y z w = 2 * L.Q (L.P (base n)) x y z w := by
  simp only [Q_apply, P_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact L.DD_two (L.deg_lower (r := 2) hx j) _ _ _

lemma QQPPD {x : F n} (hx : L.deg 3 x) (y z w : F n) :
    L.Q (L.Q (L.P (L.P (L.D (base n))))) x y z w =
      L.Q (L.Q (L.P (L.P (base n)))) x y z w := by
  simp only [Q_apply, P_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  exact L.D_one (L.deg_lower (r := 1) (L.deg_lower (r := 2) hx j) l) _ _ _

lemma P_one (hv : L.simpleVacuum) {x y z w : F n}
    (hx : L.deg 1 x) (hy : L.deg 0 y) (hz : L.deg 0 z) (hw : L.deg 1 w) :
    L.P (base n) x y z w = ip x w * ip z y := by
  simp only [P_apply, base_apply]
  calc
    _ = ∑ i, ip (L.a i x) (L.a i w) * ip z y := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact L.vac_swap hv (L.deg_lower (r := 0) hx i) hy hz (L.deg_lower (r := 0) hw i)
    _ = _ := by rw [← Finset.sum_mul, L.deg_ip hx, Nat.cast_one, one_mul]

lemma PP_two (hv : L.simpleVacuum) {x y z w : F n}
    (hx : L.deg 2 x) (hy : L.deg 0 y) (hz : L.deg 0 z) (hw : L.deg 2 w) :
    L.P (L.P (base n)) x y z w = 2 * ip x w * ip z y := by
  rw [P_apply]
  have h (i) := L.P_one hv (L.deg_lower (r := 1) hx i) hy hz (L.deg_lower (r := 1) hw i)
  simp only [h, ← Finset.sum_mul, L.deg_ip hx, Nat.cast_ofNat]

lemma PPP_three (hv : L.simpleVacuum) {x y z w : F n}
    (hx : L.deg 3 x) (hy : L.deg 0 y) (hz : L.deg 0 z) (hw : L.deg 3 w) :
    L.P (L.P (L.P (base n))) x y z w = 6 * ip x w * ip z y := by
  rw [P_apply]
  have h (i) := L.PP_two hv (L.deg_lower (r := 2) hx i) hy hz (L.deg_lower (r := 2) hw i)
  simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, L.deg_ip hx, Nat.cast_ofNat]
  ring

lemma one_product (hv : L.simpleVacuum) {x y z w : F n}
    (hx : L.deg 1 x) (hy : L.deg 1 y) (hz : L.deg 1 z) (hw : L.deg 1 w) :
    ip x y * ip z w =
      ∑ i, ∑ j, ip (L.a i x) (L.a j w) * ip (L.a j z) (L.a i y) := by
  have ex : ip x y = ∑ i, ip (L.a i x) (L.a i y) := by
    rw [L.deg_ip hx, Nat.cast_one, one_mul]
  have ez : ip z w = ∑ j, ip (L.a j z) (L.a j w) := by
    rw [L.deg_ip hz, Nat.cast_one, one_mul]
  rw [ex, ez, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact L.vac_swap hv (L.deg_lower (r := 0) hx i) (L.deg_lower (r := 0) hy i)
    (L.deg_lower (r := 0) hz j) (L.deg_lower (r := 0) hw j)

lemma one_cancel (hv : L.simpleVacuum) {ι : Type} [Fintype ι] (x w : ι → F n)
    {y z : F n} (hx : ∀ l, L.deg 1 (x l)) (hw : ∀ l, L.deg 1 (w l))
    (hy : L.deg 1 y) (hz : L.deg 1 z)
    (ho : ∀ i j, ∑ l, ip (L.a i (x l)) (L.a j (w l)) = 0) :
    ∑ l, ip (x l) y * ip z (w l) = 0 := by
  simp_rw [fun l => L.one_product hv (hx l) hy hz (hw l)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul, ho, zero_mul]

def apart (x w : F n) : Prop := ∀ i j, ip (L.a i x) (L.a j w) = 0

lemma cross_two (hv : L.simpleVacuum) {x y z w : F n}
    (hx : L.deg 2 x) (hy : L.deg 1 y) (hz : L.deg 1 z) (hw : L.deg 2 w)
    (ho : L.apart x w) : L.P (base n) x y z w = 0 := by
  simp only [P_apply, base_apply]
  refine L.one_cancel hv (fun l => L.a l x) (fun l => L.a l w)
    (L.deg_lower (r := 1) hx) (L.deg_lower (r := 1) hw) hy hz ?_
  intro i j
  calc
    _ = ∑ l, ip (L.a l (L.a i x)) (L.a l (L.a j w)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [L.aa i l, L.aa j l w, ip_neg_left, ip_neg_right, neg_neg]
    _ = 0 := by rw [L.deg_ip (L.deg_lower (r := 1) hx i), ho i j, mul_zero]

set_option maxHeartbeats 600000 in
lemma cross_three (hv : L.simpleVacuum) {x y z w : F n}
    (hx : L.deg 3 x) (hy : L.deg 1 y) (hz : L.deg 1 z) (hw : L.deg 3 w)
    (ho : L.apart x w) : L.P (L.P (base n)) x y z w = 0 := by
  have h := L.one_cancel hv (fun p : Fin n × Fin n => L.a p.2 (L.a p.1 x))
    (fun p => L.a p.2 (L.a p.1 w))
    (fun p => L.deg_lower (r := 1) (L.deg_lower (r := 2) hx p.1) p.2)
    (fun p => L.deg_lower (r := 1) (L.deg_lower (r := 2) hw p.1) p.2) hy hz
  simp only [P_apply, base_apply]
  rw [← Fintype.sum_prod_type']
  apply h
  intro i j
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ l, ∑ m, ip (L.a m (L.a l (L.a i x))) (L.a m (L.a l (L.a j w))) := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [L.aa i m (L.a l x), L.aa i l x, L.aa j m (L.a l w), L.aa j l w]
      simp only [map_neg, neg_neg]
    _ = ∑ l, ip (L.a l (L.a i x)) (L.a l (L.a j w)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [L.deg_ip (L.deg_lower (r := 1) (L.deg_lower (r := 2) hx i) l),
        Nat.cast_one, one_mul]
    _ = 0 := by rw [L.deg_ip (L.deg_lower (r := 2) hx i), ho i j, mul_zero]

def overlap (x z : F n) : ℝ :=
  ∑ i, ∑ j, ip (L.a i x) (L.a j x) * ip (L.a i z) (L.a j z)

lemma overlap_eq (x z : F n) : L.overlap x z = L.Q (L.P (base n)) x x z z := by
  simp only [overlap, Q_apply, P_apply, base_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ip_sym (L.a i x)]

lemma overlap_one (hv : L.simpleVacuum) {x z : F n}
    (hx : L.deg 1 x) (hz : L.deg 1 z) (ho : ip x z = 0) : L.overlap x z = 0 := by
  rw [overlap_eq, Q_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [L.P_one hv hx (L.deg_lower (r := 0) hx i) (L.deg_lower (r := 0) hz i) hz, ho, zero_mul]

lemma overlap_two (hv : L.simpleVacuum) {x z : F n}
    (hx : L.deg 2 x) (hz : L.deg 2 z) (ho : L.apart x z) : L.overlap x z = 0 := by
  rw [overlap_eq, Q_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact L.cross_two hv hx (L.deg_lower (r := 1) hx i) (L.deg_lower (r := 1) hz i) hz ho

-- The last two terms vanish by mixed orthogonality and ordinary orthogonality.
set_option maxHeartbeats 800000 in
lemma overlap_three (hv : L.simpleVacuum) {x z : F n}
    (hx : L.deg 3 x) (hz : L.deg 3 z) (ho : L.apart x z) (he : ip x z = 0) :
    L.overlap x z ≤ ip x x * ip z z := by
  have h₂ : L.Q (L.Q (L.P (L.P (base n)))) x x z z = 0 := by
    rw [Q_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Q_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact L.cross_three hv hx
      (L.deg_lower (r := 1) (L.deg_lower (r := 2) hx i) j)
      (L.deg_lower (r := 1) (L.deg_lower (r := 2) hz i) j) hz ho
  have h₃ : L.Q (L.Q (L.Q (L.P (L.P (L.P (base n)))))) x x z z = 0 := by
    simp only [Q_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun l _ => ?_
    rw [L.PPP_three hv hx
      (L.deg_lower (r := 0) (L.deg_lower (r := 1) (L.deg_lower (r := 2) hx i) j) l)
      (L.deg_lower (r := 0) (L.deg_lower (r := 1) (L.deg_lower (r := 2) hz i) j) l) hz,
      he, mul_zero, zero_mul]
  have h := L.triple_nonneg x z
  rw [triple_expansion] at h
  change 0 ≤ 6 • (L.D (L.D (L.D (base n))) x x z z) -
      18 • (L.Q (L.P (L.D (L.D (base n)))) x x z z) +
      9 • (L.Q (L.Q (L.P (L.P (L.D (base n))))) x x z z) -
      (L.Q (L.Q (L.Q (L.P (L.P (L.P (base n)))))) x x z z) at h
  simp only [nsmul_eq_mul, L.DDD_three hx, L.QPDD hx, L.QQPPD hx, h₂, h₃, base_apply,
    ← L.overlap_eq] at h
  norm_num at h
  linarith

end Ladder

-- A rank-one perturbation acts affinely on each exterior power.
set_option maxHeartbeats 600000 in
lemma elementary_map (i j : Fin n) (t : ℝ) (x : F n) :
    ExteriorAlgebra.map (Matrix.toLin' (1 + t • Matrix.single i j (1 : ℝ))) x =
      x + t • create i (eraseOp j x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    have he : eraseOp j (algebraMap ℝ (F n) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap _ _ _
    rw [he, map_zero, smul_zero, add_zero]
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add, map_add, smul_add]
    abel
  | ι_mul x v hx =>
    have h :
        Matrix.toLin' (1 + t • Matrix.single i j (1 : ℝ)) v = v + t • (v j • vb n i) := by
      rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.single_mulVec_eq, one_mul, vb, Pi.basisFun_apply]
    change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℝ v * x) =
      ExteriorAlgebra.ι ℝ v * x + t • create i (eraseOp j (ExteriorAlgebra.ι ℝ v * x))
    rw [map_mul, ExteriorAlgebra.map_apply_ι, h, map_add, map_smul, map_smul,
      hx, erase_mul, create_apply, create_apply]
    simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero, add_zero, smul_sub]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) v (vb n i)),
      neg_mul, smul_neg]
    abel

def tangent (x : X n k) : M n →L[ℝ] X n k :=
  fderiv ℝ (fun a : M n => rho a x) 1

lemma tangent_line (x : X n k) (a : M n) :
    HasDerivAt (fun t : ℝ => rho (1 + t • a) x) (tangent x a) 0 := by
  have h : ContDiff ℝ 1 (fun b : M n => rho b x) := rho_contDiff contDiff_id contDiff_const
  exact ((h.differentiable one_ne_zero 1).hasFDerivAt.hasLineDerivAt a)

lemma line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [zero_add, one_smul] using!
    (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const v)

lemma inc_injective : Function.Injective (inc (n := n) (k := k)) := by
  intro x y h
  funext I
  rw [← ip_inc_eb x I, ← ip_inc_eb y I, h]

lemma tangent_single (x : X n k) (i j : Fin n) :
    inc (tangent x (Matrix.single i j 1)) = create i (eraseOp j (inc x)) := by
  let a : M n := Matrix.single i j 1
  let v := rho (1 + a) x - x
  have h (t : ℝ) : inc (rho (1 + t • a) x) =
      inc x + t • create i (eraseOp j (inc x)) := by
    rw [inc_rho]
    exact elementary_map i j t _
  have he : inc v = create i (eraseOp j (inc x)) := by
    have e := h 1
    rw [one_smul, one_smul] at e
    have hsum : inc x + inc v = inc x + create i (eraseOp j (inc x)) := by
      rw [← inc_add, show x + v = rho (1 + a) x from add_sub_cancel _ _, e]
    exact add_left_cancel hsum
  have hf : (fun t : ℝ => rho (1 + t • a) x) = fun t => x + t • v := by
    funext t
    apply inc_injective
    rw [h, inc_add, inc_smul, he]
  have hd := tangent_line x a
  rw [hf] at hd
  exact (congrArg inc (hd.unique (line_deriv x v))).trans he

-- This mixed Gram matrix represents the tangent pairing against every matrix.
def polar (n k : ℕ) : X n k →ₗ[ℝ] X n k →ₗ[ℝ] M n :=
  LinearMap.mk₂ ℝ
    (fun (x y : X n k) => Matrix.of fun i j : Fin n =>
      ip (eraseOp i (inc x)) (eraseOp j (inc y)))
    (by intros; ext; simp only [inc_add, Matrix.of_apply, map_add, ip_add_left, Matrix.add_apply])
    (by intros; ext; simp only [inc_smul, Matrix.of_apply, map_smul, ip_smul_left,
      Matrix.smul_apply, smul_eq_mul])
    (by intros; ext; simp only [inc_add, Matrix.of_apply, map_add, ip_add_right, Matrix.add_apply])
    (by intros; ext; simp only [inc_smul, Matrix.of_apply, map_smul, ip_smul_right,
      Matrix.smul_apply, smul_eq_mul])

lemma polar_apply (x y : X n k) (i j : Fin n) :
    polar n k x y i j = ip (eraseOp i (inc x)) (eraseOp j (inc y)) := rfl

lemma polar_transpose (x y : X n k) : (polar n k x y)ᵀ = polar n k y x := by
  ext i j
  simp only [Matrix.transpose_apply, polar_apply]
  exact ip_sym _ _

def moment (x : X n k) := polar n k x x

lemma moment_sym (x : X n k) : (moment x)ᵀ = moment x := polar_transpose _ _

lemma moment_ij (x : X n k) (i j : Fin n) : moment x i j = moment x j i := by
  simp only [moment, polar_apply]
  exact ip_sym _ _

def size (x : X n k) : ℝ := x ⬝ᵥ x

def energy (x : X n k) : ℝ := (moment x * moment x).trace

def cross (x z : X n k) : ℝ := (moment x * moment z).trace

lemma polar_trace (x y : X n k) : (polar n k x y).trace = (k : ℝ) * (x ⬝ᵥ y) := by
  rw [← ip_inc]
  exact (down n).deg_ip (Ladder.deg_down x) (inc y)

lemma moment_trace (x : X n k) : (moment x).trace = (k : ℝ) * size x :=
  polar_trace x x

lemma tangent_pair_single (x z : X n k) (i j : Fin n) :
    tangent x (Matrix.single i j 1) ⬝ᵥ z = polar n k x z j i := by
  rw [← ip_inc, tangent_single, create_adj, polar_apply]

lemma tangent_pair (x z : X n k) (a : M n) :
    tangent x a ⬝ᵥ z = (a * polar n k x z).trace := by
  have he (i j : Fin n) : Matrix.single i j (a i j) = a i j • Matrix.single i j (1 : ℝ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [Matrix.matrix_eq_sum_single a]
  simp only [map_sum, sum_dotProduct, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_single_mul, he, map_smul, smul_dotProduct, tangent_pair_single]

lemma tangent_weight (x : X n k) (i : Fin n) (I : WedgeIndex n k) :
    tangent x (Matrix.single i i 1) I = if i ∈ I.val then x I else 0 := by
  rw [← ip_inc_eb (tangent x (Matrix.single i i 1)) I, tangent_single]
  have he : ip (create i (eraseOp i (inc x))) (eb n I.val) =
      ip (inc x) (create i (eraseOp i (eb n I.val))) := by
    rw [create_adj, ip_sym (inc x), create_adj, ip_sym]
  rw [he, create_erase_eb]
  by_cases hi : i ∈ I.val
  · rw [if_pos hi, if_pos hi, ip_inc_eb]
  · rw [if_neg hi, if_neg hi, ip_zero_right]

def weight (d : V n) (I : WedgeIndex n k) : ℝ :=
  ∑ i, if i ∈ I.val then d i else 0

lemma tangent_diagonal (x : X n k) (d : V n) (I : WedgeIndex n k) :
    tangent x (Matrix.diagonal d) I = weight d I * x I := by
  have he (i : Fin n) : Matrix.single i i (d i) = d i • Matrix.single i i (1 : ℝ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [← Matrix.sum_single_eq_diagonal, map_sum, Finset.sum_apply, weight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he, map_smul, Pi.smul_apply, smul_eq_mul, tangent_weight]
  by_cases hi : i ∈ I.val <;> simp [hi]

def normal (x z : X n k) : Prop := ∀ a, tangent x a ⬝ᵥ z = 0

lemma normal_polar {x z : X n k} (h : normal x z) : polar n k x z = 0 := by
  ext i j
  rw [← tangent_pair_single]
  exact h _

lemma normal_dot (hk : 1 ≤ k) {x z : X n k} (h : normal x z) : x ⬝ᵥ z = 0 := by
  have he := polar_trace x z
  rw [normal_polar h, Matrix.trace_zero] at he
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact (mul_eq_zero.mp he.symm).resolve_left hne

lemma normal_down {x z : X n k} (h : normal x z) : (down n).apart (inc x) (inc z) := by
  intro i j
  change polar n k x z i j = 0
  rw [normal_polar h, Matrix.zero_apply]

lemma normal_up (hk : 1 ≤ k) {x z : X n k} (h : normal x z) :
    (up n).apart (inc x) (inc z) := by
  intro i j
  change ip (create i (inc x)) (create j (inc z)) = 0
  rw [create_adj, erase_create, ip_sub_right, ip_sym (inc x) (create _ _),
    create_adj, ip_sym (eraseOp i (inc z))]
  have he : ip (eraseOp j (inc x)) (eraseOp i (inc z)) = 0 := normal_down h j i
  rw [he, sub_zero]
  split
  · exact (ip_inc x z).trans (normal_dot hk h)
  · exact ip_zero_right _

lemma cross_sum (x z : X n k) :
    cross x z = ∑ i, ∑ j, moment x i j * moment z i j := by
  simp only [cross, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [moment_ij z j i]

lemma cross_down (x z : X n k) :
    cross x z = (down n).overlap (inc x) (inc z) := cross_sum x z

lemma complement_gram (x : X n k) (i j : Fin n) :
    ip (create i (inc x)) (create j (inc x)) = (size x • (1 : M n) - moment x) i j := by
  rw [create_adj, erase_create, ip_sub_right, ip_sym (inc x) (create _ _), create_adj,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, size, moment,
    polar_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, ip_inc, mul_one]
  · rw [if_neg hij, if_neg hij, ip_zero_right, mul_zero]

lemma cross_up (x z : X n k) :
    (up n).overlap (inc x) (inc z) =
      cross x z + ((n : ℝ) - 2 * (k : ℝ)) * size x * size z := by
  let a := size x • (1 : M n) - moment x
  let b := size z • (1 : M n) - moment z
  have h : (up n).overlap (inc x) (inc z) = (a * b).trace := by
    simp only [Ladder.overlap, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ip (create i (inc x)) (create j (inc x)) *
      ip (create i (inc z)) (create j (inc z)) = _
    rw [ip_sym (create i (inc z)), complement_gram, complement_gram]
  rw [h]
  simp only [a, b, sub_mul, mul_sub, Matrix.trace_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, moment_trace, cross]
  ring

lemma ip_definite {x : F n} (h : ip x x = 0) : x = 0 := by
  apply (eb n).equivFun.injective
  rw [map_zero]
  unfold ip at h
  exact dotProduct_self_eq_zero.mp h

lemma Ladder.small_overlap (L : Ladder n) (hv : L.simpleVacuum) {r : ℕ} {x z : F n}
    (hs : r ≤ 2 ∨ (r = 3 ∧ n < 9))
    (hx : L.deg r x) (hz : L.deg r z) (h1 : ip x x = 1) (he : ip x z = 0)
    (ho : L.apart x z) :
    (n : ℝ) * L.overlap x z ≤ ((r : ℝ) ^ 2 - 1) * ip z z := by
  have hp := ip_self_nonneg z
  rcases hs with hr | ⟨rfl, hn⟩
  · interval_cases r
    · have h := L.vac_swap hv hx hx hz hz
      rw [h1, he, one_mul, zero_mul] at h
      obtain rfl := ip_definite h
      simp [Ladder.overlap]
    · rw [L.overlap_one hv hx hz he]
      norm_num
    · rw [L.overlap_two hv hx hz ho]
      norm_num <;> linarith only [hp]
  have h := L.overlap_three hv hx hz ho he
  rw [h1, one_mul] at h
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hp
  norm_num
  exact_mod_cast (show n ≤ 8 by omega)

-- Transfer the small degree estimate to the original degree, including k = n.
lemma cross_bound (hk : 1 ≤ k) (hkn : k ≤ n) (hc : n.choose k ≤ n ^ 2)
    {x z : X n k} (hx : size x = 1) (ho : normal x z) :
    (n : ℝ) * cross x z ≤ ((k : ℝ) ^ 2 - 1) * size z := by
  have h1 : ip (inc x) (inc x) = 1 := (ip_inc x x).trans hx
  have he : ip (inc x) (inc z) = 0 := (ip_inc x z).trans (normal_dot hk ho)
  have hs := small_degrees hkn hc
  by_cases h : k ≤ 2 ∨ (k = 3 ∧ n < 9)
  · rw [cross_down]
    have e := (down n).small_overlap (Ladder.vac_down n) h (Ladder.deg_down x)
      (Ladder.deg_down z) h1 he (normal_down ho)
    rw [ip_inc z z] at e
    exact e
  have h' : n - k ≤ 2 ∨ (n - k = 3 ∧ n < 9) := by omega
  have e := (up n).small_overlap (Ladder.vac_up n) h' (Ladder.deg_up hkn x)
    (Ladder.deg_up hkn z) h1 he (normal_up hk ho)
  have hz : ip (inc z) (inc z) = size z := ip_inc z z
  rw [cross_up, hx, hz, Nat.cast_sub hkn] at e
  linarith only [e]

lemma size_nonneg (x : X n k) : 0 ≤ size x := by
  unfold size dotProduct
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma size_pos {x : X n k} (hx : x ≠ 0) : 0 < size x :=
  lt_of_le_of_ne (size_nonneg x) (fun h => hx (dotProduct_self_eq_zero.mp h.symm))

lemma size_smul (t : ℝ) (x : X n k) : size (t • x) = t ^ 2 * size x := by
  simp only [size, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]

lemma moment_smul (t : ℝ) (x : X n k) : moment (t • x) = t ^ 2 • moment x := by
  simp only [moment, map_smul, LinearMap.smul_apply, smul_smul, sq]

lemma energy_smul (t : ℝ) (x : X n k) : energy (t • x) = (t ^ 2) ^ 2 * energy x := by
  rw [energy, moment_smul, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, energy]
  ring

lemma ip_sq (x y : F n) : ip x y ^ 2 ≤ ip x x * ip y y := by
  simpa only [ip, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    ((eb n).equivFun x) ((eb n).equivFun y)

lemma energy_sum (x : X n k) : energy x = ∑ i, ∑ j, (moment x i j) ^ 2 := by
  change cross x x = _
  simpa only [sq] using cross_sum x x

lemma energy_nonneg (x : X n k) : 0 ≤ energy x := by
  rw [energy_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma energy_upper (x : X n k) : energy x ≤ (k : ℝ) ^ 2 * size x ^ 2 := by
  rw [energy_sum, ← mul_pow, ← moment_trace, sq (moment x).trace, Matrix.trace,
    Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact ip_sq (eraseOp i (inc x)) (eraseOp j (inc x))

lemma energy_lower (x : X n k) : ((k : ℝ) * size x) ^ 2 ≤ (n : ℝ) * energy x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i => moment x i i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [← moment_trace, energy_sum]
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg n))
  intro i _
  exact Finset.single_le_sum (f := fun j => moment x i j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma size_normal_add (hk : 1 ≤ k) {x z : X n k} (ho : normal x z) :
    size (x + z) = size x + size z := by
  unfold size
  rw [add_dotProduct, dotProduct_add, dotProduct_add, normal_dot hk ho,
    dotProduct_comm z x, normal_dot hk ho, add_zero, zero_add]

lemma moment_normal_add {x z : X n k} (ho : normal x z) :
    moment (x + z) = moment x + moment z := by
  have h : polar n k z x = 0 := by rw [← polar_transpose, normal_polar ho, Matrix.transpose_zero]
  simp only [moment, map_add, LinearMap.add_apply, h, normal_polar ho, add_zero, zero_add]

lemma energy_normal_add {x z : X n k} (ho : normal x z) :
    energy (x + z) = energy x + 2 * cross x z + energy z := by
  simp only [energy, cross, moment_normal_add ho, add_mul, mul_add, Matrix.trace_add]
  rw [Matrix.trace_mul_comm (moment z) (moment x)]
  ring

-- The normalized energy strictly decreases in every sufficiently small normal direction.
lemma drop_normal (hk : 1 ≤ k) (hkn : k ≤ n) (hc : n.choose k ≤ n ^ 2)
    {x z : X n k} (hx : size x = 1) (ho : normal x z) (hz : z ≠ 0)
    (hs : (n : ℝ) * (k : ℝ) ^ 2 * size z < 1) :
    energy (x + z) < energy x * size (x + z) ^ 2 := by
  have hp := size_pos hz
  have h₁ := cross_bound hk hkn hc hx ho
  have h₂ := energy_lower x
  rw [hx, mul_one] at h₂
  have h₃ : (n : ℝ) * energy z < size z := by
    calc
      _ ≤ (n : ℝ) * ((k : ℝ) ^ 2 * size z ^ 2) :=
        mul_le_mul_of_nonneg_left (energy_upper z) (Nat.cast_nonneg n)
      _ = (n * (k : ℝ) ^ 2 * size z) * size z := by ring
      _ < 1 * size z := mul_lt_mul_of_pos_right hs hp
      _ = _ := one_mul _
  have h₄ := mul_le_mul_of_nonneg_right h₂ hp.le
  have h₅ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (energy_nonneg x))
    (sq_nonneg (size z))
  rw [energy_normal_add ho, size_normal_add hk ho, hx]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hp, h₁, h₃, h₄, h₅]

def continuousBilinear {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (b : A →ₗ[ℝ] A →ₗ[ℝ] B) : A →L[ℝ] A →L[ℝ] B :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp b).toContinuousLinearMap

lemma bil_deriv {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (b : A →ₗ[ℝ] A →ₗ[ℝ] B) {f : ℝ → A} {v : A} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t => b (f t) (f t)) (b (f 0) v + b v (f 0)) 0 :=
  (continuousBilinear b).hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hf)

lemma bil_cont {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (b : A →ₗ[ℝ] A →ₗ[ℝ] B) : Continuous fun x => b x x :=
  (continuousBilinear b).continuous.clm_apply continuous_id

def dotB (n k : ℕ) : LinearMap.BilinForm ℝ (X n k) := dotProductBilin ℝ ℝ

def traceB (n : ℕ) : LinearMap.BilinForm ℝ (M n) :=
  LinearMap.mk₂ ℝ (fun a b : M n => Matrix.trace (a * b))
    (by intros; rw [add_mul, Matrix.trace_add])
    (by intros; rw [smul_mul_assoc, Matrix.trace_smul])
    (by intros; rw [mul_add, Matrix.trace_add])
    (by intros; rw [mul_smul_comm, Matrix.trace_smul])

lemma continuous_size : Continuous (size (n := n) (k := k)) := bil_cont (dotB n k)

lemma continuous_moment : Continuous (moment (n := n) (k := k)) := bil_cont (polar n k)

lemma continuous_energy : Continuous (energy (n := n) (k := k)) :=
  (bil_cont (traceB n)).comp continuous_moment

lemma size_zero : size (0 : X n k) = 0 := zero_dotProduct _

lemma energy_zero : energy (0 : X n k) = 0 := by
  simp [energy, moment]

def plane (x : X n k) : Submodule ℝ (X n k) :=
  (dotB n k).orthogonal (LinearMap.range (tangent x).toLinearMap)

lemma plane_normal (x : X n k) (z : plane x) : normal x z.val := by
  intro a
  have h : ∀ y ∈ LinearMap.range (tangent x).toLinearMap, y ⬝ᵥ z.val = 0 := z.property
  exact h (tangent x a) ⟨a, rfl⟩

lemma tangent_plane (x : X n k) :
    LinearMap.range (tangent x).toLinearMap ⊔ plane x = ⊤ := by
  have hr : (dotB n k).IsRefl := by
    intro a b h
    exact (dotProduct_comm b a).trans h
  refine ((LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
    (W := LinearMap.range (tangent x).toLinearMap) hr).mpr ?_).sup_eq_top
  refine Submodule.disjoint_def.mpr fun y hy hz => ?_
  have he : ∀ z ∈ LinearMap.range (tangent x).toLinearMap, z ⬝ᵥ y = 0 := hz
  exact dotProduct_self_eq_zero.mp (he y hy)

-- Tangent directions and normal directions together cover the ambient space.
def slice (x : X n k) (p : M n × plane x) : X n k := rho p.1 (x + p.2.val)

lemma slice_center (x : X n k) : slice x (1,0) = x := by simp [slice]

lemma slice_smooth (x : X n k) : ContDiff ℝ 1 (slice x) :=
  rho_contDiff (a := Prod.fst) (x := fun p : M n × plane x => x + p.2.val)
    contDiff_fst (contDiff_const.add ((plane x).subtypeL.contDiff.comp contDiff_snd))

lemma slice_surj (x : X n k) {d : (M n × plane x) →L[ℝ] X n k}
    (hd : HasFDerivAt (slice x) d (1,0)) : d.range = ⊤ := by
  have e₁ (a : M n) : d (a,0) = tangent x a := by
    have h : HasDerivAt (fun t : ℝ => slice x ((1,0) + t • (a,0))) (d (a,0)) 0 :=
      hd.hasLineDerivAt (a,0)
    have he : (fun t : ℝ => slice x ((1,0) + t • (a,0))) =
        fun t : ℝ => rho (1 + t • a) x := by
      funext t
      simp [slice]
    rw [he] at h
    exact h.unique (tangent_line x a)
  have e₂ (z : plane x) : d (0,z) = z.val := by
    have h : HasDerivAt (fun t : ℝ => slice x ((1,0) + t • (0,z))) (d (0,z)) 0 :=
      hd.hasLineDerivAt (0,z)
    have he : (fun t : ℝ => slice x ((1,0) + t • (0,z))) =
        fun t : ℝ => x + t • z.val := by
      funext t
      simp [slice]
    rw [he] at h
    exact h.unique (line_deriv _ _)
  refine eq_top_iff.mpr fun y _ => ?_
  have hy : y ∈ LinearMap.range (tangent x).toLinearMap ⊔ plane x := by
    rw [tangent_plane]
    exact Submodule.mem_top
  obtain ⟨u, ⟨a, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
  refine ⟨(a,0) + (0,⟨z,hz⟩), ?_⟩
  change d ((a,0) + (0,⟨z,hz⟩)) = tangent x a + z
  rw [map_add, e₁, e₂]

lemma slice_nhds (x : X n k) :
    Filter.map (slice x) (𝓝 (1,0)) = 𝓝 x := by
  have h := (slice_smooth x).hasStrictFDerivAt (x := (1,0)) one_ne_zero
  exact (h.map_nhds_eq_of_surj (slice_surj x h.hasFDerivAt)).trans (congrArg nhds (slice_center x))

lemma near_unit {A : Type} [TopologicalSpace A] {p : A} {f : A → M n}
    (hf : Continuous f) (he : f p = 1) : ∀ᶠ a in 𝓝 p, IsUnit (f a) := by
  have hn : (f p).det ≠ 0 := by rw [he, Matrix.det_one]; exact one_ne_zero
  filter_upwards [hf.matrix_det.continuousAt.eventually_ne hn] with a ha
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ha)

lemma near_orbit (hk : 1 ≤ k) (hkn : k ≤ n) (hc : n.choose k ≤ n ^ 2)
    {x : X n k} (hx : size x = 1) :
    ∀ᶠ y in 𝓝 x, orbit y = orbit x ∨
      ∃ v ∈ orbit y, energy v < energy x * size v ^ 2 := by
  have hs : ∀ᶠ p : M n × plane x in 𝓝 (1,0),
      (n : ℝ) * (k : ℝ) ^ 2 * size p.2.val < 1 := by
    have hf : Continuous fun p : M n × plane x =>
        (n : ℝ) * (k : ℝ) ^ 2 * size p.2.val :=
      continuous_const.mul (continuous_size.comp (continuous_subtype_val.comp continuous_snd))
    exact hf.continuousAt.eventually (gt_mem_nhds (by simp [size_zero]))
  have hu : ∀ᶠ p : M n × plane x in 𝓝 (1,0), IsUnit p.1 :=
    near_unit (f := Prod.fst) (p := ((1,0) : M n × plane x)) continuous_fst rfl
  rw [← slice_nhds x, Filter.eventually_map]
  filter_upwards [hu, hs] with p hp hsmall
  change orbit (rho p.1 (x + p.2.val)) = orbit x ∨
    ∃ v ∈ orbit (rho p.1 (x + p.2.val)), energy v < energy x * size v ^ 2
  rw [orbit_eq (mem_of_unit hp _)]
  by_cases hz : p.2.val = 0
  · left
    rw [hz, add_zero]
  exact Or.inr ⟨_, self_mem _, drop_normal hk hkn hc hx (plane_normal x p.2) hz hsmall⟩

-- Clearing the denominator makes the defining inequalities closed, even at zero.
def Best (x : X n k) : Prop :=
  size x = 1 ∧ ∀ v ∈ orbit x, energy x * size v ^ 2 ≤ energy v

lemma compact_unit (n k : ℕ) : IsCompact {x : X n k | size x = 1} := by
  have hc : IsCompact (Set.Icc (fun _ : WedgeIndex n k => (-1 : ℝ)) (fun _ => 1)) :=
    isCompact_Icc
  refine hc.of_isClosed_subset (isClosed_eq continuous_size continuous_const) ?_
  intro x hx
  change size x = 1 at hx
  have h (i : WedgeIndex n k) : x i * x i ≤ 1 := by
    rw [← hx]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  constructor
  · intro i
    change -1 ≤ x i
    nlinarith [h i]
  · intro i
    change x i ≤ 1
    nlinarith [h i]

lemma compact_best (n k : ℕ) : IsCompact {x : X n k | Best x} := by
  have e : {x : X n k | Best x} = {x | size x = 1} ∩
      ⋂ g : G n, {x | energy x * size (rho (g : M n) x) ^ 2 ≤ energy (rho (g : M n) x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Best, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · exact fun h => ⟨h.1, fun g => h.2 _ ⟨g, rfl⟩⟩
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rintro _ ⟨g, rfl⟩
      exact h' g
  rw [e]
  refine (compact_unit n k).inter_right (isClosed_iInter fun g => ?_)
  exact isClosed_le (continuous_energy.mul ((continuous_size.comp (rho_cont g.val)).pow 2))
    (continuous_energy.comp (rho_cont g.val))

lemma positive_scale (hk : 1 ≤ k) (x : X n k) {t : ℝ} (ht : 0 < t) : t • x ∈ orbit x := by
  let r := t ^ ((k : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have ha : IsUnit (r • (1 : M n)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      isUnit_iff_ne_zero]
    exact pow_ne_zero _ hr.ne'
  have he : r ^ k = t := Real.rpow_inv_natCast_pow ht.le (by omega)
  have h := mem_of_unit ha x
  rwa [rho_scalar, he] at h

lemma can_normalize {x : X n k} (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ size (r • x) = 1 := by
  have hp := size_pos hx
  refine ⟨(Real.sqrt (size x))⁻¹, by positivity, ?_⟩
  rw [size_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma closure_orbit {x y : X n k} (hy : y ∈ closure (orbit x)) :
    orbit y ⊆ closure (orbit x) := by
  rintro _ ⟨g, rfl⟩
  have hsub : rho g.val '' orbit x ⊆ orbit x := by
    rintro _ ⟨v, hv, rfl⟩
    exact orbit_subset hv ⟨g, rfl⟩
  exact closure_mono hsub (image_closure_subset_closure_image (rho_cont g.val)
    (Set.mem_image_of_mem _ hy))

lemma homogeneous_min (hk : 1 ≤ k) {x y : X n k}
    (hmin : IsMinOn energy ({v | size v = 1} ∩ closure (orbit x)) y)
    {v : X n k} (hv : v ∈ closure (orbit x)) : energy y * size v ^ 2 ≤ energy v := by
  by_cases h : v = 0
  · simp [h, energy_zero, size_zero]
  obtain ⟨r, hr, he⟩ := can_normalize h
  have hm : energy y ≤ energy (r • v) :=
    isMinOn_iff.mp hmin _ (show r • v ∈ {w | size w = 1} ∩ closure (orbit x) from
      ⟨he, closure_orbit hv (positive_scale hk v hr)⟩)
  rw [energy_smul] at hm
  rw [size_smul] at he
  apply le_of_mul_le_mul_left _ (show 0 < (r ^ 2) ^ 2 by positivity)
  calc
    _ = energy y * (r ^ 2 * size v) ^ 2 := by ring
    _ = energy y := by rw [he, one_pow, mul_one]
    _ ≤ _ := hm

-- A minimizer in the closure must belong to the orbit by the strict decrease.
lemma best_on_orbit (hk : 1 ≤ k) (hkn : k ≤ n) (hc : n.choose k ≤ n ^ 2)
    {x : X n k} (hx : x ≠ 0) : ∃ y : X n k, Best y ∧ orbit x = orbit y := by
  let S : Set (X n k) := {v | size v = 1} ∩ closure (orbit x)
  have hS : IsCompact S := (compact_unit n k).inter_right isClosed_closure
  obtain ⟨r, hr, he⟩ := can_normalize hx
  have hne : S.Nonempty := ⟨r • x, he, subset_closure (positive_scale hk x hr)⟩
  obtain ⟨y, hy, hmin⟩ := hS.exists_isMinOn hne continuous_energy.continuousOn
  have hb : Best y :=
    ⟨hy.1, fun _ hv => homogeneous_min hk hmin (closure_orbit hy.2 hv)⟩
  refine ⟨y, hb, ?_⟩
  obtain ⟨w, hw, hwo⟩ := mem_closure_iff_nhds.mp hy.2 _ (near_orbit hk hkn hc hb.1)
  rcases hw with h | ⟨v, hv, hlt⟩
  · exact (orbit_eq hwo).symm.trans h
  · exact (hlt.not_ge (homogeneous_min hk hmin (subset_closure (orbit_subset hwo hv)))).elim

lemma energy_deriv_value (x v : X n k) :
    traceB n (moment x) (polar n k x v + polar n k v x) +
      traceB n (polar n k x v + polar n k v x) (moment x) =
      4 * (tangent x (moment x) ⬝ᵥ v) := by
  have h : (moment x * polar n k v x).trace = (moment x * polar n k x v).trace := by
    have he := Matrix.trace_transpose_mul (moment x) (polar n k x v)
    rwa [moment_sym, polar_transpose] at he
  change (moment x * (polar n k x v + polar n k v x)).trace +
    ((polar n k x v + polar n k v x) * moment x).trace = _
  rw [Matrix.trace_mul_comm (polar n k x v + polar n k v x), mul_add,
    Matrix.trace_add, h, tangent_pair]
  ring

lemma energy_deriv {f : ℝ → X n k} {v : X n k} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t => energy (f t)) (4 * (tangent (f 0) (moment (f 0)) ⬝ᵥ v)) 0 := by
  have hm : HasDerivAt (fun t => moment (f t))
      (polar n k (f 0) v + polar n k v (f 0)) 0 := bil_deriv (polar n k) hf
  rw [← energy_deriv_value]
  exact bil_deriv (traceB n) hm

lemma size_deriv {f : ℝ → X n k} {v : X n k} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t => size (f t)) (2 * (v ⬝ᵥ f 0)) 0 := by
  rw [two_mul, dotProduct_comm v (f 0)]
  have h : HasDerivAt (fun t => size (f t)) (f 0 ⬝ᵥ v + v ⬝ᵥ f 0) 0 :=
    bil_deriv (dotB n k) hf
  rwa [dotProduct_comm v (f 0)] at h

-- Differentiate along the Gram matrix itself to obtain an eigenvector equation.
set_option maxHeartbeats 600000 in
lemma stationary {x : X n k} (hx : Best x) :
    tangent x (moment x) = energy x • x := by
  let v := tangent x (moment x)
  let f : ℝ → X n k := fun t => rho (1 + t • moment x) x
  have hf : HasDerivAt f v 0 := tangent_line x (moment x)
  have h0 : f 0 = x := by simp [f]
  have hv : v ⬝ᵥ x = energy x := tangent_pair x x (moment x)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (1 + t • moment x) :=
    near_unit (f := fun t : ℝ => 1 + t • moment x) (p := (0 : ℝ))
      (continuous_const.add (continuous_id.smul continuous_const)) (by simp)
  have hmin : IsLocalMin
      (fun t => energy (f t) - energy x * (size (f t) * size (f t))) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, energy (f 0) - energy x * (size (f 0) * size (f 0)) ≤
      energy (f t) - energy x * (size (f t) * size (f t))
    rw [h0, hx.1, one_mul, mul_one, sub_self]
    filter_upwards [hu] with t ht
    apply sub_nonneg.mpr
    rw [← sq]
    exact hx.2 _ (mem_of_unit ht x)
  have hd := energy_deriv hf
  have hs := size_deriv hf
  rw [h0, hv] at hs
  rw [h0] at hd
  have he := hmin.hasDerivAt_eq_zero (hd.sub ((hs.mul hs).const_mul (energy x)))
  rw [h0, hx.1] at he
  change 4 * (v ⬝ᵥ v) - _ = 0 at he
  change v = _
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  have hu' : x ⬝ᵥ x = 1 := hx.1
  have hv' : x ⬝ᵥ v = energy x := (dotProduct_comm x v).trans hv
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hv', hv, hu']
  linarith only [he]

lemma tangent_rotate (u : M n) (h : u * uᵀ = 1) (x : X n k) (a : M n) :
    tangent (rho u x) a = rho u (tangent x (uᵀ * a * u)) := by
  let b := uᵀ * a * u
  have he : (fun t : ℝ => rho (1 + t • a) (rho u x)) =
      (fun t : ℝ => rho u (rho (1 + t • b) x)) := by
    funext t
    rw [← rho_mul, ← rho_mul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, show u * b = a * u by
        dsimp [b]
        rw [← mul_assoc, ← mul_assoc, h, one_mul]]
  have hd := tangent_line (rho u x) a
  rw [he] at hd
  let c : X n k →L[ℝ] X n k := (minorMat k u).mulVecLin.toContinuousLinearMap
  have hder : HasDerivAt (fun t : ℝ => rho u (rho (1 + t • b) x))
      (rho u (tangent x b)) 0 :=
    c.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (tangent_line x b)
  exact hd.unique hder

lemma rotate_size (u : M n) (h : uᵀ * u = 1) (x : X n k) :
    size (rho u x) = size x := by
  unfold size
  rw [rho_adjoint, ← rho_mul, h, rho_one]

lemma rotate_moment (u : M n) (h₁ : uᵀ * u = 1) (h₂ : u * uᵀ = 1) (x : X n k) :
    moment (rho u x) = u * moment x * uᵀ := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro a
  calc
    _ = tangent (rho u x) a ⬝ᵥ rho u x := (tangent_pair _ _ _).symm
    _ = tangent x (uᵀ * a * u) ⬝ᵥ x := by
      rw [tangent_rotate u h₂, rho_adjoint, ← rho_mul, h₁, rho_one]
    _ = (uᵀ * a * u * moment x).trace := tangent_pair _ _ _
    _ = _ := by
      rw [← mul_assoc a (u * moment x) uᵀ, Matrix.trace_mul_cycle a (u * moment x) uᵀ]
      simp only [mul_assoc]

lemma rotate_energy (u : M n) (h₁ : uᵀ * u = 1) (h₂ : u * uᵀ = 1) (x : X n k) :
    energy (rho u x) = energy x := by
  have hm : (u * moment x * uᵀ) * (u * moment x * uᵀ) =
      u * (moment x * moment x) * uᵀ := by
    rw [← mul_assoc (u * moment x * uᵀ), ← mul_assoc (u * moment x * uᵀ),
      mul_assoc (u * moment x) uᵀ u, h₁, mul_one, mul_assoc u]
  unfold energy
  rw [rotate_moment u h₁ h₂, hm, Matrix.trace_mul_cycle, h₁, one_mul]

lemma orth_diagonal (x : X n k) :
    ∃ u : M n, uᵀ * u = 1 ∧ u * uᵀ = 1 ∧
      ∃ d : V n, u * moment x * uᵀ = Matrix.diagonal d := by
  have hh : (moment x).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (moment_sym x)
  let w := hh.eigenvectorUnitary
  let u : M n := ↑(star w)
  have ht : uᵀ = (w : M n) := by
    simp only [u, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  refine ⟨u, ?_, ?_, RCLike.ofReal ∘ hh.eigenvalues, ?_⟩
  · rw [ht]
    exact Unitary.coe_mul_star_self w
  · rw [ht]
    exact Unitary.coe_star_mul_self w
  · rw [ht]
    have he := hh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    exact he

lemma diagonal_best {x : X n k} (hx : Best x) :
    ∃ y : X n k, Best y ∧ energy y = energy x ∧ ∃ d : V n, moment y = Matrix.diagonal d := by
  obtain ⟨u, h₁, h₂, d, hd⟩ := orth_diagonal x
  have hu : IsUnit u := ⟨⟨u, uᵀ, h₂, h₁⟩, rfl⟩
  have he := rotate_energy u h₁ h₂ x
  refine ⟨rho u x, ⟨(rotate_size u h₁ x).trans hx.1, ?_⟩, he, d, ?_⟩
  · rw [he, orbit_eq (mem_of_unit hu x)]
    exact hx.2
  · exact (rotate_moment u h₁ h₂ x).trans hd

def supp (x : X n k) : Set (WedgeIndex n k) := {I | x I ≠ 0}

def DiagBest (x : X n k) : Prop := Best x ∧ ∃ d : V n, moment x = Matrix.diagonal d

-- For a diagonal Gram matrix, the eigenvector equation fixes every occupied weight.
lemma supp_pair {x y : X n k} (hx : DiagBest x) (hy : Best y) (hs : supp y ⊆ supp x) :
    (moment x * moment y).trace = energy x := by
  obtain ⟨hx, d, hd⟩ := hx
  have h : tangent y (moment x) = energy x • y := by
    funext I
    rw [hd, tangent_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : y I = 0
    · rw [hi, mul_zero, mul_zero]
    have hne : x I ≠ 0 := hs (show I ∈ supp y from hi)
    have he := congrFun (stationary hx) I
    rw [hd, tangent_diagonal, Pi.smul_apply, smul_eq_mul] at he
    rw [(mul_eq_mul_right_iff.mp he).resolve_right hne]
  have h1 : y ⬝ᵥ y = 1 := hy.1
  change (moment x * polar n k y y).trace = _
  rw [← tangent_pair, h, smul_dotProduct, smul_eq_mul, h1, mul_one]

lemma supp_energy {x y : X n k} (hx : DiagBest x) (hy : DiagBest y) (he : supp x = supp y) :
    energy x = energy y := by
  rw [← supp_pair hx hy.1 he.ge, ← supp_pair hy hx.1 he.le, Matrix.trace_mul_comm]

lemma finite_energies (n k : ℕ) : (energy '' {x : X n k | Best x}).Finite := by
  classical
  have h : ∀ s : Set (WedgeIndex n k), ∃ a : ℝ,
      ∀ x : X n k, DiagBest x → supp x = s → energy x = a := by
    intro s
    by_cases hs : ∃ y : X n k, DiagBest y ∧ supp y = s
    · obtain ⟨y, hy, hsy⟩ := hs
      exact ⟨energy y, fun _ hx hsx => supp_energy hx hy (hsx.trans hsy.symm)⟩
    exact ⟨0, fun x hx hsx => (hs ⟨x, hx, hsx⟩).elim⟩
  choose f hf using h
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he, hd⟩ := diagonal_best hx
  exact ⟨supp y, (hf (supp y) y ⟨hy, hd⟩ rfl).symm.trans he⟩

-- On the compact set of minimizing vectors, energy and hence the orbit are locally constant.
lemma near_best (hk : 1 ≤ k) (hkn : k ≤ n) (hc : n.choose k ≤ n ^ 2)
    {x : X n k} (hx : Best x) :
    ∀ᶠ y in 𝓝 x, Best y → orbit y = orbit x := by
  let A := energy '' {y : X n k | Best y} \ {energy x}
  have ha : IsClosed A := (finite_energies n k).sdiff.isClosed
  have hne : energy x ∉ A := fun h => h.2 (Set.mem_singleton _)
  have he : ∀ᶠ y in 𝓝 x, energy y ∉ A :=
    continuous_energy.continuousAt (ha.isOpen_compl.mem_nhds hne)
  filter_upwards [he, near_orbit hk hkn hc hx.1] with y hy h
  intro hb
  have hval : energy y = energy x := by
    by_contra h'
    exact hy ⟨⟨y, hb, rfl⟩, h'⟩
  rcases h with h | ⟨v, hv, hv'⟩
  · exact h
  · rw [← hval] at hv'
    exact (hv'.not_ge (hb.2 v hv)).elim

lemma bounded_finite (hk : 1 ≤ k) (hkn : k ≤ n) (hc : n.choose k ≤ n ^ 2) :
    (Set.range (orbit (n := n) (k := k))).Finite := by
  let U (x : X n k) := {y : X n k | Best y → orbit y = orbit x}
  obtain ⟨t, _, ht⟩ := (compact_best n k).elim_nhds_subcover U
    (fun _ hx => near_best hk hkn hc hx)
  refine ((t.finite_toSet.insert (0 : X n k)).image orbit).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x = 0
  · exact ⟨0, Set.mem_insert _ _, by rw [hx]⟩
  obtain ⟨y, hy, he⟩ := best_on_orbit hk hkn hc hx
  obtain ⟨z, hz, hu⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact ⟨z, Set.mem_insert_of_mem _ hz, (he.trans (hu hy)).symm⟩

end ExteriorOrbits

theorem OMA.solution : type_of% @OMA.S_mo_499644.main := by
  intro n k hk hkn
  constructor
  · exact ExteriorOrbits.finite_to_open
  · rintro ⟨x, hx⟩
    exact ExteriorOrbits.bounded_finite hk hkn (ExteriorOrbits.choose_bound hx)

end
