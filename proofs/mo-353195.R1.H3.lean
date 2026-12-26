import OMAReductions.R_mo_353195_R1

open CoxeterSystem

namespace OMA.H3Dev

section GeomRep

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The vector space `ℝ^{(B)}` for the geometric representation of a Coxeter system. -/
abbrev GeomV (B : Type) := B →₀ ℝ

/-- The cosine pairing `B(e_i, e_j) = -cos(π / M i j)`.
Note that in Lean `Real.pi / (0 : ℝ) = 0`, so `M i j = 0` gives `-Real.cos 0 = -1`,
`M i i = 1` gives `-Real.cos π = 1`, and `M i j = 2` gives `-Real.cos (π / 2) = 0`. -/
noncomputable def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  -Real.cos (Real.pi / (M i j : ℝ))

lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  simp [cEntry, M.symmetric i j]

@[simp]
lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]

lemma cEntry_le_zero_of_ne (M : CoxeterMatrix B) {i j : B} (h : i ≠ j) :
    cEntry M i j ≤ 0 := by
  unfold cEntry
  have hne1 : M i j ≠ 1 := M.off_diagonal i j h
  rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
  · simp [h0]
  · have h2 : 2 ≤ M i j := by omega
    have hpi_nonneg : 0 ≤ Real.pi / (M i j : ℝ) := by positivity
    have hpi_le : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 := by
      gcongr
      exact_mod_cast h2
    have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi_le⟩
    linarith

/-- The symmetric bilinear form on `GeomV B`. -/
noncomputable def bform (M : CoxeterMatrix B) (u v : GeomV B) : ℝ :=
  u.sum fun i a => v.sum fun j b => a * b * cEntry M i j

lemma bform_single_left (M : CoxeterMatrix B) (i : B) (v : GeomV B) :
    bform M (Finsupp.single i 1) v = v.sum fun j b => b * cEntry M i j := by
  simp [bform]

lemma bform_single_right (M : CoxeterMatrix B) (u : GeomV B) (j : B) :
    bform M u (Finsupp.single j 1) = u.sum fun i a => a * cEntry M i j := by
  simp [bform]

lemma bform_single_single (M : CoxeterMatrix B) (i j : B) :
    bform M (Finsupp.single i 1) (Finsupp.single j 1) = cEntry M i j := by
  simp [bform]

lemma bform_symm (M : CoxeterMatrix B) (u v : GeomV B) : bform M u v = bform M v u := by
  unfold bform
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun j _ => Finsupp.sum_congr fun i _ => ?_
  rw [cEntry_symm]; ring

lemma bform_add_right (M : CoxeterMatrix B) (u v w : GeomV B) :
    bform M u (v + w) = bform M u v + bform M u w := by
  unfold bform
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Finsupp.sum_add_index'] <;> intros <;> ring

lemma bform_smul_right (M : CoxeterMatrix B) (u v : GeomV B) (r : ℝ) :
    bform M u (r • v) = r * bform M u v := by
  unfold bform
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Finsupp.sum_smul_index' (by intros; ring), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ => by ring

lemma bform_add_left (M : CoxeterMatrix B) (u v w : GeomV B) :
    bform M (u + v) w = bform M u w + bform M v w := by
  rw [bform_symm, bform_add_right, bform_symm M w u, bform_symm M w v]

lemma bform_smul_left (M : CoxeterMatrix B) (u v : GeomV B) (r : ℝ) :
    bform M (r • u) v = r * bform M u v := by
  rw [bform_symm, bform_smul_right, bform_symm]

/-- The linear functional `v ↦ B(e_i, v)`. -/
noncomputable def bformLin (M : CoxeterMatrix B) (i : B) : GeomV B →ₗ[ℝ] ℝ where
  toFun v := bform M (Finsupp.single i 1) v
  map_add' v w := bform_add_right M _ v w
  map_smul' r v := by simp [bform_smul_right]

@[simp]
lemma bformLin_apply (M : CoxeterMatrix B) (i : B) (v : GeomV B) :
    bformLin M i v = bform M (Finsupp.single i 1) v := rfl

lemma bformLin_single (M : CoxeterMatrix B) (i j : B) :
    bformLin M i (Finsupp.single j 1) = cEntry M i j := by
  simp [bform_single_single]

/-- The simple reflection linear map `σ_i(v) = v - 2 B(e_i, v) e_i`. -/
noncomputable def sigmaEnd (M : CoxeterMatrix B) (i : B) : Module.End ℝ (GeomV B) where
  toFun v := v - (2 * bformLin M i v) • Finsupp.single i 1
  map_add' v w := by
    simp only [map_add, mul_add, add_smul]
    abel
  map_smul' r v := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    ring_nf

lemma sigmaEnd_apply (M : CoxeterMatrix B) (i : B) (v : GeomV B) :
    sigmaEnd M i v = v - (2 * bformLin M i v) • Finsupp.single i 1 := rfl

lemma sigmaEnd_single_self (M : CoxeterMatrix B) (i : B) :
    sigmaEnd M i (Finsupp.single i 1) = -Finsupp.single i 1 := by
  rw [sigmaEnd_apply, bformLin_single, cEntry_self]
  ext k
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_neg, Pi.sub_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul]
  ring

lemma sigmaEnd_mul_self (M : CoxeterMatrix B) (i : B) :
    sigmaEnd M i * sigmaEnd M i = 1 := by
  apply LinearMap.ext; intro v
  change sigmaEnd M i (sigmaEnd M i v) = v
  rw [sigmaEnd_apply, sigmaEnd_apply, map_sub, map_smul, bformLin_single, cEntry_self]
  simp only [smul_eq_mul, mul_one]
  ext k
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma bform_sigmaEnd (M : CoxeterMatrix B) (i : B) (u v : GeomV B) :
    bform M (sigmaEnd M i u) (sigmaEnd M i v) = bform M u v := by
  simp only [sigmaEnd_apply, sub_eq_add_neg, bform_add_left, bform_add_right,
    ← neg_smul, bform_smul_left, bform_smul_right, bformLin_apply]
  rw [bform_symm M u (Finsupp.single i 1), bform_single_single, cEntry_self]
  ring

lemma sigmaEnd_pow_pair_of_fix (M : CoxeterMatrix B) (i j : B) (v : GeomV B)
    (hi : bformLin M i v = 0) (hj : bformLin M j v = 0) :
    ((sigmaEnd M i * sigmaEnd M j) ^ M i j) v = v := by
  have hstep : ∀ n : ℕ, ((sigmaEnd M i * sigmaEnd M j) ^ n) v = v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply,
        sigmaEnd_apply M j v, hj, mul_zero, zero_smul, sub_zero,
        sigmaEnd_apply M i v, hi, mul_zero, zero_smul, sub_zero]
  exact hstep (M i j)

/-- On the 2-plane `span {e_i, e_j}` with `M i j = m ≥ 2`, `σ_i ∘ σ_j` satisfies
`(σ_i ∘ σ_j)^m = id`. -/
lemma sigmaEnd_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sigmaEnd M i * sigmaEnd M j) ^ M i j = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one, sigmaEnd_mul_self]
  rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
  · rw [h0, pow_zero]
  set m := M i j with hm
  have h2 : 2 ≤ m := by
    have hne1 : m ≠ 1 := M.off_diagonal i j hij
    omega
  set θ : ℝ := Real.pi / (m : ℝ) with hθ
  set c : ℝ := Real.cos θ with hc
  have hcij : cEntry M i j = -c := rfl
  have hcji : cEntry M j i = -c := by rw [cEntry_symm]; rfl
  have hs_pos : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      exact div_lt_self Real.pi_pos this
  have hsin_sq : 1 - c ^ 2 = Real.sin θ ^ 2 := by
    rw [hc]; linarith [Real.sin_sq_add_cos_sq θ]
  have hdet_ne : 1 - c ^ 2 ≠ 0 := by rw [hsin_sq]; positivity
  -- Compute action of `R = σ_i * σ_j` on `e_i` and `e_j`
  set R : Module.End ℝ (GeomV B) := sigmaEnd M i * sigmaEnd M j with hR
  set ei : GeomV B := Finsupp.single i 1 with hei
  set ej : GeomV B := Finsupp.single j 1 with hej
  have hRei : R ei = (4 * c ^ 2 - 1) • ei + (2 * c) • ej := by
    rw [hR, Module.End.mul_apply, sigmaEnd_apply M j ei, bformLin_single, hcji,
      sigmaEnd_apply M i, map_sub, map_smul, bformLin_single, cEntry_self, bformLin_single, hcij]
    simp only [smul_eq_mul, ← hei, ← hej]
    ext k; simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hRej : R ej = (-2 * c) • ei + (-1) • ej := by
    rw [hR, Module.End.mul_apply, sigmaEnd_single_self, map_neg, sigmaEnd_apply,
      bformLin_single, hcij]
    simp only [← hei, ← hej]
    ext k; simp only [Finsupp.coe_neg, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- Closed form for `R^n` on `ei` and `ej` via `sin((2n+1)θ)` / `sin θ`
  have hpow : ∀ n : ℕ,
      (R ^ n) ei = (Real.sin ((2 * n + 1) * θ) / Real.sin θ) • ei +
                   (Real.sin (2 * n * θ) / Real.sin θ) • ej ∧
      (R ^ n) ej = (-Real.sin (2 * n * θ) / Real.sin θ) • ei +
                   (-Real.sin ((2 * n - 1 : ℝ) * θ) / Real.sin θ) • ej := by
    intro n
    have hsne : Real.sin θ ≠ 0 := ne_of_gt hs_pos
    induction n with
    | zero =>
      constructor
      · simp [hsne]
      · simp [Real.sin_neg, hsne]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have htrig1 : Real.sin ((2 * ↑(n + 1) + 1) * θ) =
          (4 * c ^ 2 - 1) * Real.sin ((2 * n + 1) * θ) - 2 * c * Real.sin (2 * n * θ) := by
        have e1 : (2 * ↑(n + 1) + 1) * θ = (2 * n + 1) * θ + 2 * θ := by push_cast; ring
        have e2 : 2 * n * θ = (2 * n + 1) * θ - θ := by ring
        have hcos2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := by rw [hc, Real.cos_two_mul]
        have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * c := by rw [hc, Real.sin_two_mul]
        rw [e1, e2, Real.sin_add, Real.sin_sub, hcos2, hsin2]; ring
      have htrig2 : Real.sin (2 * ↑(n + 1) * θ) =
          2 * c * Real.sin ((2 * n + 1) * θ) - Real.sin (2 * n * θ) := by
        have e1 : 2 * ↑(n + 1) * θ = (2 * n + 1) * θ + θ := by push_cast; ring
        have e2 : 2 * n * θ = (2 * n + 1) * θ - θ := by ring
        rw [e1, e2, Real.sin_add, Real.sin_sub, hc]; ring
      constructor
      · rw [pow_succ', Module.End.mul_apply, h1, map_add, map_smul, map_smul, hRei, hRej]
        rw [htrig1, htrig2]
        ext k; simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; field_simp [hsne]; ring
      · rw [pow_succ', Module.End.mul_apply, h2, map_add, map_smul, map_smul, hRei, hRej]
        have htrig_ei : -Real.sin (2 * ↑(n + 1) * θ) =
            (4 * c ^ 2 - 1) * (-Real.sin (2 * n * θ)) - 2 * c * (-Real.sin ((2 * n - 1 : ℝ) * θ)) := by
          have e1 : (2 * n - 1 : ℝ) * θ = 2 * n * θ - θ := by ring
          have e2 : 2 * ↑(n + 1) * θ = 2 * n * θ + 2 * θ := by push_cast; ring
          have hcos2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := by rw [hc, Real.cos_two_mul]
          have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * c := by rw [hc, Real.sin_two_mul]
          rw [e1, e2, Real.sin_sub, Real.sin_add, hcos2, hsin2, hc]; ring
        have htrig_ej : -Real.sin ((2 * ↑(n + 1) - 1 : ℝ) * θ) =
            2 * c * (-Real.sin (2 * n * θ)) - (-Real.sin ((2 * n - 1 : ℝ) * θ)) := by
          have e1 : (2 * ↑(n + 1) - 1 : ℝ) * θ = 2 * n * θ + θ := by push_cast; ring
          have e2 : (2 * n - 1 : ℝ) * θ = 2 * n * θ - θ := by ring
          rw [e1, e2, Real.sin_add, Real.sin_sub, hc]; ring
        rw [htrig_ei, htrig_ej]
        ext k; simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; field_simp [hsne]; ring
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmθ : (m : ℝ) * θ = Real.pi := by rw [hθ]; field_simp [hm_ne]
  have hsne : Real.sin θ ≠ 0 := ne_of_gt hs_pos
  have hRm_ei : (R ^ m) ei = ei := by
    rw [(hpow m).1]
    have e1 : (2 * (m : ℝ) + 1) * θ = θ + 2 * Real.pi := by linarith [hmθ]
    have e2 : 2 * (m : ℝ) * θ = 2 * Real.pi := by linarith [hmθ]
    rw [e1, e2, Real.sin_add_two_pi, Real.sin_two_pi]
    simp [hsne]
  have hRm_ej : (R ^ m) ej = ej := by
    rw [(hpow m).2]
    have e1 : 2 * (m : ℝ) * θ = 2 * Real.pi := by linarith [hmθ]
    have e2 : (2 * (m : ℝ) - 1) * θ = -θ + 2 * Real.pi := by linarith [hmθ]
    rw [e1, e2, Real.sin_two_pi, Real.sin_add_two_pi, Real.sin_neg]
    simp [hsne]
  -- Decompose any `v` as `α • ei + β • ej + w` with `w ⊥ ei, ej`
  apply LinearMap.ext; intro v
  set a : ℝ := bformLin M i v
  set b : ℝ := bformLin M j v
  set α : ℝ := (a + c * b) / (1 - c ^ 2)
  set β : ℝ := (b + c * a) / (1 - c ^ 2)
  set w : GeomV B := v - α • ei - β • ej
  have hwi : bformLin M i w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, ei, ej, bformLin_single, cEntry_self, hcij,
      α, β]
    field_simp [hdet_ne]; ring
  have hwj : bformLin M j w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, ei, ej, bformLin_single, cEntry_self, hcji,
      α, β]
    field_simp [hdet_ne]; ring
  have hv_eq : v = α • ei + β • ej + w := by simp only [w]; abel
  change (R ^ m) v = v
  rw [hv_eq, map_add, map_add, map_smul, map_smul, hRm_ei, hRm_ej,
    sigmaEnd_pow_pair_of_fix M i j w hwi hwj]

/-- The geometric representation `ρ : W →* Module.End ℝ (GeomV B)`. -/
noncomputable def geomRep : W →* Module.End ℝ (GeomV B) :=
  cs.lift ⟨sigmaEnd M, sigmaEnd_mul_pow_eq_one M⟩

@[simp]
lemma geomRep_simple (i : B) : geomRep cs (cs.simple i) = sigmaEnd M i :=
  cs.lift_apply_simple _ i

lemma bform_geomRep (w : W) (u v : GeomV B) :
    bform M (geomRep cs w u) (geomRep cs w v) = bform M u v := by
  refine cs.simple_induction (p := fun w => ∀ u v, bform M (geomRep cs w u) (geomRep cs w v) = bform M u v)
    w (fun i u v => by rw [geomRep_simple, bform_sigmaEnd])
    (fun u v => by rw [map_one]; rfl)
    (fun w₁ w₂ ih₁ ih₂ u v => by rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, ih₁, ih₂])
    u v

lemma geomRep_inv_apply (w : W) (v : GeomV B) :
    geomRep cs w⁻¹ (geomRep cs w v) = v := by
  change (geomRep cs w⁻¹ * geomRep cs w) v = v
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

lemma geomRep_apply_inv (w : W) (v : GeomV B) :
    geomRep cs w (geomRep cs w⁻¹ v) = v := by
  change (geomRep cs w * geomRep cs w⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

lemma geomRep_eq_refl (u : W) (i : B) (v : GeomV B) :
    geomRep cs (u * cs.simple i * u⁻¹) v =
      v - (2 * bform M (geomRep cs u (Finsupp.single i 1)) v) •
        geomRep cs u (Finsupp.single i 1) := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, geomRep_simple,
    sigmaEnd_apply, map_sub, map_smul, geomRep_apply_inv, bformLin_apply,
    ← bform_geomRep cs u (Finsupp.single i 1) (geomRep cs u⁻¹ v), geomRep_apply_inv]

/-- Positive cone `V⁺ = {v ≠ 0 | ∀ i, 0 ≤ v i}`. -/
def VPos (v : GeomV B) : Prop := v ≠ 0 ∧ ∀ i, 0 ≤ v i

/-- Negative cone `V⁻ = {v ≠ 0 | ∀ i, v i ≤ 0}`. -/
def VNeg (v : GeomV B) : Prop := v ≠ 0 ∧ ∀ i, v i ≤ 0

lemma vpos_single (i : B) : VPos (Finsupp.single i (1 : ℝ)) := by
  classical
  refine ⟨Finsupp.single_ne_zero.mpr one_ne_zero, fun k => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

lemma vneg_iff_vpos_neg {v : GeomV B} : VNeg v ↔ VPos (-v) := by
  simp only [VNeg, VPos, neg_ne_zero, Finsupp.coe_neg, Pi.neg_apply, neg_nonneg]

lemma vpos_add {u v : GeomV B} (hu : VPos u) (hv : VPos v) : VPos (u + v) := by
  refine ⟨?_, fun k => add_nonneg (hu.2 k) (hv.2 k)⟩
  intro h
  apply hu.1
  ext k
  have hk : u k + v k = 0 := by simpa using congrArg (fun f : GeomV B => f k) h
  change u k = 0
  linarith [hu.2 k, hv.2 k]

lemma vpos_smul {r : ℝ} (hr : 0 < r) {v : GeomV B} (hv : VPos v) : VPos (r • v) := by
  refine ⟨smul_ne_zero (ne_of_gt hr) hv.1, fun k => mul_nonneg hr.le (hv.2 k)⟩

lemma vpos_comb {a b : ℝ} {u v : GeomV B} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : 0 < a ∨ 0 < b) (hu : VPos u) (hv : VPos v) : VPos (a • u + b • v) := by
  rcases hne with ha' | hb'
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp [vpos_smul ha' hu]
    · exact vpos_add (vpos_smul ha' hu) (vpos_smul hb' hv)
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp [vpos_smul hb' hv]
    · exact vpos_add (vpos_smul ha' hu) (vpos_smul hb' hv)

lemma not_vpos_and_vneg {v : GeomV B} (hp : VPos v) (hn : VNeg v) : False := by
  apply hp.1
  ext k
  exact le_antisymm (hn.2 k) (hp.2 k)

/-- If `v ∈ V⁺` and `σ_i(v) ∈ V⁻`, then `v` is a positive scalar multiple of `e_i`. -/
lemma eq_smul_single_of_vpos_sigmaEnd_vneg {i : B} {v : GeomV B}
    (hp : VPos v) (hn : VNeg (sigmaEnd M i v)) : ∃ c : ℝ, 0 < c ∧ v = c • Finsupp.single i 1 := by
  have hother : ∀ k, k ≠ i → v k = 0 := by
    intro k hk
    have h1 : sigmaEnd M i v k = v k := by
      rw [sigmaEnd_apply]
      simp [Finsupp.single_eq_of_ne hk]
    have h2 : v k ≤ 0 := by rw [← h1]; exact hn.2 k
    exact le_antisymm h2 (hp.2 k)
  have hpos_i : 0 < v i := by
    refine lt_of_le_of_ne (hp.2 i) ?_
    intro h0
    apply hp.1
    ext k
    by_cases hk : k = i
    · subst hk; exact h0.symm
    · exact hother k hk
  refine ⟨v i, hpos_i, ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Finsupp.single_eq_of_ne hk, hother k hk]

/-- If `v ∈ V⁺`, `B(v, v) = 1`, and `σ_i(v) ∈ V⁻`, then `v = e_i`. -/
lemma eq_single_of_vpos_sigmaEnd_vneg {i : B} {v : GeomV B}
    (hp : VPos v) (hnorm : bform M v v = 1) (hn : VNeg (sigmaEnd M i v)) :
    v = Finsupp.single i 1 := by
  obtain ⟨c, hc, hveq⟩ := eq_smul_single_of_vpos_sigmaEnd_vneg hp hn
  have hcsq : c ^ 2 = 1 := by
    rw [hveq, bform_smul_left, bform_smul_right, bform_single_single, cEntry_self] at hnorm
    linarith
  have hc1 : c = 1 := by nlinarith
  rw [hveq, hc1, one_smul]

/-- If `v ≠ c • e_i` has a positive coordinate `≠ i`, and `σ_i(v) ∈ V⁺ ∪ V⁻`, then `σ_i(v) ∈ V⁺`. -/
lemma sigmaEnd_vpos_of_ne_smul_single {i : B} {v : GeomV B}
    (hother : ∃ k, k ≠ i ∧ 0 < v k)
    (hsign : VPos (sigmaEnd M i v) ∨ VNeg (sigmaEnd M i v)) :
    VPos (sigmaEnd M i v) := by
  rcases hsign with h | h
  · exact h
  · obtain ⟨k, hk, hvk⟩ := hother
    have hcoeff : sigmaEnd M i v k = v k := by
      rw [sigmaEnd_apply]
      simp [Finsupp.single_eq_of_ne hk]
    have hle : v k ≤ 0 := by rw [← hcoeff]; exact h.2 k
    linarith

/-! ### Dihedral positivity -/

/-- Exact coefficients for `σ_i, σ_j` applied to `α e_i + β e_j`. -/
lemma sigmaEnd_comb_left {i j : B} (α β : ℝ) :
    sigmaEnd M i (α • Finsupp.single i 1 + β • Finsupp.single j 1) =
      (2 * (-cEntry M i j) * β - α) • Finsupp.single i 1 + β • Finsupp.single j 1 := by
  rw [sigmaEnd_apply, map_add, map_smul, map_smul, bformLin_single, bformLin_single, cEntry_self]
  simp only [smul_eq_mul, mul_one]
  ext k
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma sigmaEnd_comb_right {i j : B} (α β : ℝ) :
    sigmaEnd M j (α • Finsupp.single i 1 + β • Finsupp.single j 1) =
      α • Finsupp.single i 1 + (2 * (-cEntry M i j) * α - β) • Finsupp.single j 1 := by
  rw [sigmaEnd_apply, map_add, map_smul, map_smul, bformLin_single, bformLin_single, cEntry_self,
    cEntry_symm M j i]
  simp only [smul_eq_mul, mul_one]
  ext k
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- For an alternating word of length `k` ending in `j`, if `M i j = 0` or `k < M i j`,
then `ρ(π (alternatingWord i j k))(e_i)` is a non-negative nontrivial combination of `e_i, e_j`. -/
lemma geomRep_alternatingWord_coeffs {i j : B} (hij : i ≠ j) :
    ∀ k : ℕ, (M i j = 0 ∨ k < M i j) →
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ (0 < α ∨ 0 < β) ∧
        geomRep cs (cs.wordProd (alternatingWord i j k)) (Finsupp.single i 1) =
          α • Finsupp.single i 1 + β • Finsupp.single j 1 := by
  rcases Nat.eq_zero_or_pos (M i j) with h0 | hpos
  · -- Case `M i j = 0`: `c = 1`, exact integer coefficients `(k+1, k)` / `(k, k+1)`
    have hc : -cEntry M i j = 1 := by simp [cEntry, h0]
    have hform : ∀ k : ℕ,
        geomRep cs (cs.wordProd (alternatingWord i j k)) (Finsupp.single i 1) =
          (if Even k then ((k + 1 : ℕ) : ℝ) else (k : ℝ)) • Finsupp.single i 1 +
          (if Even k then (k : ℝ) else ((k + 1 : ℕ) : ℝ)) • Finsupp.single j 1 := by
      intro k
      induction k with
      | zero => simp [alternatingWord]
      | succ k ih =>
        rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, geomRep_simple, ih]
        by_cases hk : Even k
        · have hk' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simp only [hk, hk', ↓reduceIte, sigmaEnd_comb_right, hc]
          ext x; simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; push_cast; ring
        · have hk' : Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simp only [hk, hk', ↓reduceIte, sigmaEnd_comb_left, hc]
          ext x; simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; push_cast; ring
    intro k _
    refine ⟨_, _, ?_, ?_, ?_, hform k⟩
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · split_ifs
      · left; positivity
      · right; positivity
  · -- Case `M i j = m ≥ 2`: `c = cos(π/m)`, exact sine coefficients
    set m := M i j with hm
    have h2 : 2 ≤ m := by
      have hne1 : m ≠ 1 := M.off_diagonal i j hij
      omega
    set θ : ℝ := Real.pi / (m : ℝ) with hθ
    have hc : -cEntry M i j = Real.cos θ := by simp [cEntry, hθ, hm]
    have hθ_pos : 0 < θ := by positivity
    have hsin_pos : 0 < Real.sin θ := by
      apply Real.sin_pos_of_pos_of_lt_pi hθ_pos
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      exact div_lt_self Real.pi_pos this
    have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
    have hform : ∀ k : ℕ,
        geomRep cs (cs.wordProd (alternatingWord i j k)) (Finsupp.single i 1) =
          (if Even k then Real.sin ((k + 1 : ℕ) * θ) / Real.sin θ
           else Real.sin (k * θ) / Real.sin θ) • Finsupp.single i 1 +
          (if Even k then Real.sin (k * θ) / Real.sin θ
           else Real.sin ((k + 1 : ℕ) * θ) / Real.sin θ) • Finsupp.single j 1 := by
      intro k
      induction k with
      | zero => simp [alternatingWord, hsin_ne]
      | succ k ih =>
        rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, geomRep_simple, ih]
        have htrig : 2 * Real.cos θ * Real.sin ((k + 1 : ℕ) * θ) - Real.sin (k * θ) =
            Real.sin ((k + 1 + 1 : ℕ) * θ) := by
          have e1 : ((k + 1 + 1 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
          have e2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
          rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
        by_cases hk : Even k
        · have hk' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simp only [hk, hk', ↓reduceIte, sigmaEnd_comb_right, hc]
          have hcoeff : 2 * Real.cos θ * (Real.sin ((k + 1 : ℕ) * θ) / Real.sin θ) -
              Real.sin (k * θ) / Real.sin θ = Real.sin ((k + 1 + 1 : ℕ) * θ) / Real.sin θ := by
            rw [← mul_div_assoc, ← sub_div, htrig]
          rw [hcoeff]
        · have hk' : Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simp only [hk, hk', ↓reduceIte, sigmaEnd_comb_left, hc]
          have hcoeff : 2 * Real.cos θ * (Real.sin ((k + 1 : ℕ) * θ) / Real.sin θ) -
              Real.sin (k * θ) / Real.sin θ = Real.sin ((k + 1 + 1 : ℕ) * θ) / Real.sin θ := by
            rw [← mul_div_assoc, ← sub_div, htrig]
          rw [hcoeff]
    intro k hk
    have hkm : k < m := hk.resolve_left (by intro h0; rw [hm] at h0; omega)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have h1_nonneg : 0 ≤ Real.sin ((k + 1 : ℕ) * θ) / Real.sin θ := by
      apply div_nonneg _ hsin_pos.le
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have hle : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
        calc ((k + 1 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * (Real.pi / m) := rfl
          _ ≤ (m : ℝ) * (Real.pi / m) := by gcongr
          _ = Real.pi := by field_simp [hm_ne]
    have h2_nonneg : 0 ≤ Real.sin (k * θ) / Real.sin θ := by
      apply div_nonneg _ hsin_pos.le
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have hle : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show k ≤ m by omega)
        calc (k : ℝ) * θ = (k : ℝ) * (Real.pi / m) := rfl
          _ ≤ (m : ℝ) * (Real.pi / m) := by gcongr
          _ = Real.pi := by field_simp [hm_ne]
    have hpos_or : 0 < Real.sin ((k + 1 : ℕ) * θ) / Real.sin θ ∨
        0 < Real.sin (k * θ) / Real.sin θ := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · left; simp [hsin_ne]
      · right
        apply div_pos _ hsin_pos
        apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · have hlt : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
          calc (k : ℝ) * θ = (k : ℝ) * (Real.pi / m) := rfl
            _ < (m : ℝ) * (Real.pi / m) := by gcongr
            _ = Real.pi := by field_simp [hm_ne]
    refine ⟨_, _, ?_, ?_, ?_, hform k⟩
    · split_ifs
      · exact h1_nonneg
      · exact h2_nonneg
    · split_ifs
      · exact h2_nonneg
      · exact h1_nonneg
    · split_ifs
      · exact hpos_or
      · exact hpos_or.symm

/-! ### Tits's Theorem and Faithfulness of the Geometric Representation -/

/-- Tits's theorem: `ρ(w)(e_i) ∈ V⁺` if `ℓ(w s_i) > ℓ(w)`, and `ρ(w)(e_i) ∈ V⁻` if `ℓ(w s_i) < ℓ(w)`. -/
theorem tits_pos_neg :
    ∀ (n : ℕ) (w : W), cs.length w = n → ∀ i : B,
      (¬ cs.IsRightDescent w i → VPos (geomRep cs w (Finsupp.single i 1))) ∧
      (cs.IsRightDescent w i → VNeg (geomRep cs w (Finsupp.single i 1))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw i
    constructor
    · -- Case 1: `¬ cs.IsRightDescent w i`, i.e., `ℓ(w s_i) > ℓ(w)`
      intro hi
      by_cases hw1 : w = 1
      · subst hw1; simpa using vpos_single i
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => by subst h; exact hi hj
      -- Walk down along the alternating word `alternatingWord i j k`:
      -- `w_k = w * π ((alternatingWord i j k).reverse)` has length `n - k`.
      have hexists : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
          cs.length (w * cs.wordProd (alternatingWord i j k).reverse) = n - k ∧
          ¬ cs.IsRightDescent (w * cs.wordProd (alternatingWord i j k).reverse) i ∧
          ¬ cs.IsRightDescent (w * cs.wordProd (alternatingWord i j k).reverse) j := by
        -- Find the largest `k ≤ n` with `ℓ(w_k) = n - k`
        let P : ℕ → Prop := fun k =>
          k ≤ n ∧ cs.length (w * cs.wordProd (alternatingWord i j k).reverse) = n - k
        have hstep : ∀ k : ℕ, P k → 1 ≤ k →
            ¬ cs.IsRightDescent (w * cs.wordProd (alternatingWord i j k).reverse) i ∧
            ¬ cs.IsRightDescent (w * cs.wordProd (alternatingWord i j k).reverse) j ∨
            P (k + 1) := by
          intro k ⟨hk_le, hk_len⟩ hk1
          set wk := w * cs.wordProd (alternatingWord i j k).reverse with hwk
          have hnext_eq : (alternatingWord i j (k + 1)).reverse =
              (alternatingWord i j k).reverse ++ [if Even k then j else i] := by
            rw [alternatingWord_succ', List.reverse_cons]
          have hwk1 : w * cs.wordProd (alternatingWord i j (k + 1)).reverse =
              wk * cs.simple (if Even k then j else i) := by
            rw [hnext_eq, wordProd_append, wordProd_singleton, ← mul_assoc]
          have hprev_eq : (alternatingWord i j k).reverse =
              (alternatingWord i j (k - 1)).reverse ++ [if Even (k - 1) then j else i] := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega]
            rw [alternatingWord_succ', List.reverse_cons]
          have hwk_prev : wk * cs.simple (if Even (k - 1) then j else i) =
              w * cs.wordProd (alternatingWord i j (k - 1)).reverse := by
            rw [hwk, hprev_eq, wordProd_append, wordProd_singleton, mul_assoc, mul_assoc,
              cs.simple_mul_simple_self, mul_one]
          have hnot_prev : ¬ cs.IsRightDescent wk (if Even (k - 1) then j else i) := by
            intro hd
            have hlt : cs.length (wk * cs.simple (if Even (k - 1) then j else i)) < cs.length wk := hd
            rw [hwk_prev, hk_len] at hlt
            have hge : n - (k - 1) ≤ cs.length (w * cs.wordProd (alternatingWord i j (k - 1)).reverse) := by
              have htri := cs.length_mul_le
                (w * cs.wordProd (alternatingWord i j (k - 1)).reverse)
                (cs.wordProd (alternatingWord i j (k - 1)).reverse)⁻¹
              have hmul : w * cs.wordProd (alternatingWord i j (k - 1)).reverse *
                  (cs.wordProd (alternatingWord i j (k - 1)).reverse)⁻¹ = w := by simp
              rw [hmul, cs.length_inv, hw] at htri
              have hwl := cs.length_wordProd_le (alternatingWord i j (k - 1)).reverse
              rw [List.length_reverse, length_alternatingWord] at hwl
              omega
            exact absurd hlt (by omega)
          by_cases hd_next : cs.IsRightDescent wk (if Even k then j else i)
          · right
            have hdec : cs.length (wk * cs.simple (if Even k then j else i)) + 1 = cs.length wk :=
              (cs.isRightDescent_iff).mp hd_next
            rw [← hwk1, hk_len] at hdec
            exact ⟨by omega, by omega⟩
          · left
            by_cases hk_even : Even k
            · have hk1_odd : ¬ Even (k - 1) := by
                intro h
                have : Even ((k - 1) + 1) → ¬ Even (k - 1) := by
                  simp [Nat.even_add_one]
                rw [show (k - 1) + 1 = k by omega] at this
                exact this hk_even h
              simp only [hk_even, ↓reduceIte] at hd_next
              simp only [hk1_odd, ↓reduceIte] at hnot_prev
              exact ⟨hnot_prev, hd_next⟩
            · have hk1_even : Even (k - 1) := by
                have : ¬ Even ((k - 1) + 1) ↔ Even (k - 1) := by
                  simp [Nat.even_add_one]
                rw [show (k - 1) + 1 = k by omega] at this
                exact this.mp hk_even
              simp only [hk_even, ↓reduceIte] at hd_next
              simp only [hk1_even, ↓reduceIte] at hnot_prev
              exact ⟨hd_next, hnot_prev⟩
        have hP1 : P 1 := by
          refine ⟨by have : 0 < n := by rw [← hw]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hj
                     exact this, ?_⟩
          have ha1 : (alternatingWord i j 1).reverse = [j] := by simp [alternatingWord]
          rw [ha1, wordProd_singleton]
          have := (cs.isRightDescent_iff).mp hj
          omega
        have hgo : ∀ (d k : ℕ), 1 ≤ k → P k → n - k = d →
            ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ n ∧
              cs.length (w * cs.wordProd (alternatingWord i j k').reverse) = n - k' ∧
              ¬ cs.IsRightDescent (w * cs.wordProd (alternatingWord i j k').reverse) i ∧
              ¬ cs.IsRightDescent (w * cs.wordProd (alternatingWord i j k').reverse) j := by
          intro d
          induction d with
          | zero =>
            intro k hk1 hPk hd
            have hk_eq : k = n := by omega
            have h0 : cs.length (w * cs.wordProd (alternatingWord i j k).reverse) = 0 := by
              rw [hPk.2]; omega
            have h1 : w * cs.wordProd (alternatingWord i j k).reverse = 1 :=
              cs.length_eq_zero_iff.mp h0
            exact ⟨k, hk1, hPk.1, hPk.2, by rw [h1]; exact cs.not_isRightDescent_one i,
              by rw [h1]; exact cs.not_isRightDescent_one j⟩
          | succ d ih_d =>
            intro k hk1 hPk hd
            rcases hstep k hPk hk1 with hdone | hnext
            · exact ⟨k, hk1, hPk.1, hPk.2, hdone.1, hdone.2⟩
            · exact ih_d (k + 1) (by omega) hnext (by omega)
        exact hgo (n - 1) 1 le_rfl hP1 rfl
      obtain ⟨k, hk1, hk_le, hk_len, hni, hnj⟩ := hexists
      set wk := w * cs.wordProd (alternatingWord i j k).reverse with hwk
      have hkm : M i j = 0 ∨ k < M i j := by
        rcases Nat.eq_zero_or_pos (M i j) with h0 | hm_pos
        · exact Or.inl h0
        · right
          by_contra hge
          push Not at hge
          set m := M i j with hm
          have hwm_len : cs.length (w * cs.wordProd (alternatingWord i j m).reverse) = n - m := by
            have hrev_append : ∀ d : ℕ, ∃ rest : List B, rest.length = d ∧
                (alternatingWord i j (m + d)).reverse =
                  (alternatingWord i j m).reverse ++ rest := by
              intro d
              induction d with
              | zero => exact ⟨[], rfl, by simp⟩
              | succ d ihd =>
                obtain ⟨rest, hrlen, hreq⟩ := ihd
                refine ⟨rest ++ [if Even (m + d) then j else i], by simp [hrlen], ?_⟩
                rw [show m + (d + 1) = (m + d) + 1 by omega, alternatingWord_succ',
                  List.reverse_cons, hreq, List.append_assoc]
            obtain ⟨rest, hrlen, hreq⟩ := hrev_append (k - m)
            have hk_eq : m + (k - m) = k := by omega
            rw [hk_eq] at hreq
            have hwk_eq : wk = (w * cs.wordProd (alternatingWord i j m).reverse) * cs.wordProd rest := by
              rw [hwk, hreq, wordProd_append, ← mul_assoc]
            have hle1 : cs.length (w * cs.wordProd (alternatingWord i j m).reverse) ≤ n - m := by
              have htri := cs.length_le_length_mul_add_right
                (w * cs.wordProd (alternatingWord i j m).reverse) (cs.wordProd rest)
              rw [← hwk_eq, hk_len] at htri
              have hrl := (cs.length_wordProd_le rest).trans hrlen.le
              omega
            have hge1 : n - m ≤ cs.length (w * cs.wordProd (alternatingWord i j m).reverse) := by
              have htri := cs.length_mul_le
                (w * cs.wordProd (alternatingWord i j m).reverse)
                (cs.wordProd (alternatingWord i j m))
              have hmul : w * cs.wordProd (alternatingWord i j m).reverse *
                  cs.wordProd (alternatingWord i j m) = w := by
                rw [mul_assoc, cs.wordProd_reverse, inv_mul_cancel, mul_one]
              rw [hmul, hw] at htri
              have hml := (cs.length_wordProd_le (alternatingWord i j m)).trans
                (by rw [length_alternatingWord])
              omega
            omega
          -- From `w = wm * π (alternatingWord i j m) = wm * π (alternatingWord j i m)`:
          -- `alternatingWord j i m` ends in `i`!
          have hbr : cs.wordProd (alternatingWord i j m) = cs.wordProd (alternatingWord j i m) := by
            have h := cs.prod_alternatingWord_eq_prod_alternatingWord_sub i j m (by omega)
            rw [show M i j * 2 - m = m by omega] at h
            exact h
          have hws : w * cs.simple i =
              (w * cs.wordProd (alternatingWord i j m).reverse) *
                cs.wordProd (alternatingWord i j (m - 1)) := by
            have hmul : w = (w * cs.wordProd (alternatingWord i j m).reverse) *
                cs.wordProd (alternatingWord i j m) := by
              rw [mul_assoc, cs.wordProd_reverse, inv_mul_cancel, mul_one]
            have hend : alternatingWord j i m = alternatingWord i j (m - 1) ++ [i] := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega]
              rw [alternatingWord_succ, List.concat_eq_append]
            conv_lhs => rw [hmul, hbr, hend, wordProd_append, wordProd_singleton,
              mul_assoc (w * cs.wordProd (alternatingWord i j m).reverse),
              mul_assoc (cs.wordProd (alternatingWord i j (m - 1))),
              cs.simple_mul_simple_self, mul_one]
          have hlt : cs.length (w * cs.simple i) < cs.length w := by
            calc cs.length (w * cs.simple i)
                ≤ cs.length (w * cs.wordProd (alternatingWord i j m).reverse) +
                    cs.length (cs.wordProd (alternatingWord i j (m - 1))) := by
                  rw [hws]; exact cs.length_mul_le _ _
              _ ≤ (n - m) + (m - 1) := by
                  rw [hwm_len]
                  exact Nat.add_le_add_left
                    ((cs.length_wordProd_le _).trans (by rw [length_alternatingWord])) _
              _ < n := by omega
              _ = cs.length w := hw.symm
          exact hi hlt
      obtain ⟨α, β, hα, hβ, hne, hcomb⟩ := geomRep_alternatingWord_coeffs cs hij k hkm
      have hw_eq : w = wk * cs.wordProd (alternatingWord i j k) := by
        rw [hwk, mul_assoc, cs.wordProd_reverse, inv_mul_cancel, mul_one]
      rw [hw_eq, map_mul, Module.End.mul_apply, hcomb, map_add, map_smul, map_smul]
      have hlt_wk : cs.length wk < n := by rw [hk_len]; omega
      have hpi : VPos (geomRep cs wk (Finsupp.single i 1)) :=
        (ih _ hlt_wk wk rfl i).1 hni
      have hpj : VPos (geomRep cs wk (Finsupp.single j 1)) :=
        (ih _ hlt_wk wk rfl j).1 hnj
      exact vpos_comb hα hβ hne hpi hpj
    · -- Case 2: `cs.IsRightDescent w i`, i.e., `ℓ(w s_i) < ℓ(w)`
      intro hi
      have hlen : cs.length (w * cs.simple i) < n := by rw [← hw]; exact hi
      have hnot : ¬ cs.IsRightDescent (w * cs.simple i) i := by
        rwa [← cs.isRightDescent_iff_not_isRightDescent_mul]
      have hpos : VPos (geomRep cs (w * cs.simple i) (Finsupp.single i 1)) :=
        (ih _ hlen (w * cs.simple i) rfl i).1 hnot
      rw [map_mul, Module.End.mul_apply, geomRep_simple, sigmaEnd_single_self, map_neg] at hpos
      exact vneg_iff_vpos_neg.mpr hpos

theorem tits_pos {w : W} {i : B} (h : ¬ cs.IsRightDescent w i) :
    VPos (geomRep cs w (Finsupp.single i 1)) :=
  (tits_pos_neg cs (cs.length w) w rfl i).1 h

theorem tits_neg {w : W} {i : B} (h : cs.IsRightDescent w i) :
    VNeg (geomRep cs w (Finsupp.single i 1)) :=
  (tits_pos_neg cs (cs.length w) w rfl i).2 h

theorem tits_pos_or_neg (w : W) (i : B) :
    VPos (geomRep cs w (Finsupp.single i 1)) ∨ VNeg (geomRep cs w (Finsupp.single i 1)) := by
  by_cases h : cs.IsRightDescent w i
  · exact Or.inr (tits_neg cs h)
  · exact Or.inl (tits_pos cs h)

/-- The geometric representation is faithful! -/
theorem geomRep_eq_one_iff {w : W} : geomRep cs w = 1 ↔ w = 1 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
    have hn := tits_neg cs hi
    rw [h] at hn
    exact not_vpos_and_vneg (vpos_single i) hn
  · rintro rfl; simp

theorem geomRep_injective : Function.Injective (geomRep cs) := by
  intro w₁ w₂ h
  have h1 : geomRep cs (w₁⁻¹ * w₂) = 1 := by
    apply LinearMap.ext; intro v
    rw [map_mul, Module.End.mul_apply, ← h]
    exact geomRep_inv_apply cs w₁ v
  exact inv_mul_eq_one.mp ((geomRep_eq_one_iff cs).mp h1)

/-! ### Positive roots and the Strong Exchange Property -/

/-- A positive root of `cs` associated to a reflection `t`. -/
def IsPosRootOf (t : W) (α : GeomV B) : Prop :=
  VPos α ∧ bform M α α = 1 ∧
  (∃ u i, α = geomRep cs u (Finsupp.single i 1)) ∧
  ∀ v : GeomV B, geomRep cs t v = v - (2 * bform M α v) • α

lemma exists_posRootOf {t : W} (ht : cs.IsReflection t) : ∃ α : GeomV B, IsPosRootOf cs t α := by
  obtain ⟨u, i, rfl⟩ := ht
  rcases tits_pos_or_neg cs u i with hpos | hneg
  · refine ⟨geomRep cs u (Finsupp.single i 1), hpos, ?_, ⟨u, i, rfl⟩, geomRep_eq_refl cs u i⟩
    rw [bform_geomRep, bform_single_single, cEntry_self]
  · refine ⟨-geomRep cs u (Finsupp.single i 1), vneg_iff_vpos_neg.mp hneg, ?_, ?_, ?_⟩
    · have : bform M (-geomRep cs u (Finsupp.single i 1)) (-geomRep cs u (Finsupp.single i 1)) =
          bform M (geomRep cs u (Finsupp.single i 1)) (geomRep cs u (Finsupp.single i 1)) := by
        rw [show -geomRep cs u (Finsupp.single i 1) = (-1 : ℝ) • geomRep cs u (Finsupp.single i 1) by simp,
          bform_smul_left, bform_smul_right]; ring
      rw [this, bform_geomRep, bform_single_single, cEntry_self]
    · exact ⟨u * cs.simple i, i, by rw [map_mul, Module.End.mul_apply, geomRep_simple,
        sigmaEnd_single_self, map_neg]⟩
    · intro v
      rw [geomRep_eq_refl]
      have h1 : bform M (-geomRep cs u (Finsupp.single i 1)) v =
          -bform M (geomRep cs u (Finsupp.single i 1)) v := by
        rw [show -geomRep cs u (Finsupp.single i 1) = (-1 : ℝ) • geomRep cs u (Finsupp.single i 1) by simp,
          bform_smul_left]; ring
      rw [h1]
      ext k; simp only [Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_neg, Pi.sub_apply,
        Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

lemma geomRep_posRootOf_pos_or_neg {t : W} {α : GeomV B} (hα : IsPosRootOf cs t α) (w : W) :
    VPos (geomRep cs w α) ∨ VNeg (geomRep cs w α) := by
  obtain ⟨u, i, rfl⟩ := hα.2.2.1
  rw [← Module.End.mul_apply, ← map_mul]
  exact tits_pos_or_neg cs (w * u) i

lemma geomRep_posRootOf_self {t : W} {α : GeomV B} (hα : IsPosRootOf cs t α) :
    geomRep cs t α = -α := by
  rw [hα.2.2.2 α, hα.2.1]
  ext k; simp only [Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_neg, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Sign-flip lemma: if `α` is a positive root and `ρ(π ω)(α) ∈ V⁻`, then for some `k < ω.length`,
`ρ(π (ω.drop (k+1)))(α) = e_{ω[k]}`. -/
lemma exists_drop_eq_single {t : W} {α : GeomV B} (hα : IsPosRootOf cs t α) :
    ∀ (ω : List B), VNeg (geomRep cs (cs.wordProd ω) α) →
      ∃ k : ℕ, ∃ hk : k < ω.length,
        geomRep cs (cs.wordProd (ω.drop (k + 1))) α = Finsupp.single (ω[k]'hk) 1 := by
  intro ω
  induction ω with
  | nil =>
    intro hneg
    rw [wordProd_nil, map_one] at hneg
    exact False.elim (not_vpos_and_vneg hα.1 hneg)
  | cons i ω' ih =>
    intro hneg
    rw [wordProd_cons, map_mul, Module.End.mul_apply, geomRep_simple] at hneg
    rcases geomRep_posRootOf_pos_or_neg cs hα (cs.wordProd ω') with hpos | hneg'
    · have hnorm : bform M (geomRep cs (cs.wordProd ω') α) (geomRep cs (cs.wordProd ω') α) = 1 := by
        rw [bform_geomRep, hα.2.1]
      exact ⟨0, by simp, eq_single_of_vpos_sigmaEnd_vneg hpos hnorm hneg⟩
    · obtain ⟨k, hk, heq⟩ := ih hneg'
      exact ⟨k + 1, by simp; omega, by simpa using heq⟩

/-- **Strong Exchange Property (right version)**: for any word `ω` and reflection `t`,
if `ℓ(π ω * t) < ℓ(π ω)`, then `π ω * t = π (ω.eraseIdx k)` for some `k < ω.length`. -/
theorem strong_exchange_right {ω : List B} {t : W} (ht : cs.IsReflection t)
    (hlt : cs.length (cs.wordProd ω * t) < cs.length (cs.wordProd ω)) :
    ∃ k : ℕ, k < ω.length ∧ cs.wordProd ω * t = cs.wordProd (ω.eraseIdx k) := by
  obtain ⟨α, hα⟩ := exists_posRootOf cs ht
  have hneg : VNeg (geomRep cs (cs.wordProd ω) α) := by
    rcases geomRep_posRootOf_pos_or_neg cs hα (cs.wordProd ω) with hpos | hneg
    · exfalso
      -- Apply sign-flip to a reduced word `ρ` for `w * t`, since `ρ(w * t)(α) = -ρ(w)(α) ∈ V⁻`
      obtain ⟨ρ, hρ_red, hρ_eq⟩ := cs.exists_isReduced (cs.wordProd ω * t)
      have hneg_wt : VNeg (geomRep cs (cs.wordProd ρ) α) := by
        rw [← hρ_eq, map_mul, Module.End.mul_apply, geomRep_posRootOf_self cs hα, map_neg]
        exact vneg_iff_vpos_neg.mpr (by simpa using hpos)
      obtain ⟨k, hk, heq⟩ := exists_drop_eq_single cs hα ρ hneg_wt
      set u := cs.wordProd (ρ.drop (k + 1)) with hu
      have hconj : u * t * u⁻¹ = cs.simple (ρ[k]'hk) := by
        apply geomRep_injective cs
        apply LinearMap.ext; intro v
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hα.2.2.2,
          map_sub, map_smul, geomRep_apply_inv, heq, ← bform_geomRep cs u α (geomRep cs u⁻¹ v),
          geomRep_apply_inv, heq, geomRep_simple, sigmaEnd_apply, bformLin_apply]
      have hmul : cs.wordProd ρ * t = cs.wordProd (ρ.eraseIdx k) := by
        have hsplit : cs.wordProd ρ =
            cs.wordProd (ρ.take k) * cs.simple (ρ[k]'hk) * u := by
          conv_lhs => rw [← List.take_append_drop k ρ]
          have hdrop : ρ.drop k = (ρ[k]'hk) :: ρ.drop (k + 1) := List.drop_eq_getElem_cons hk
          rw [hdrop, wordProd_append, wordProd_cons, mul_assoc]
        have htu : u * t = cs.simple (ρ[k]'hk) * u := by
          rw [← hconj, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
        rw [hsplit, mul_assoc, mul_assoc, htu, ← mul_assoc (cs.simple _),
          cs.simple_mul_simple_self, one_mul, ← wordProd_append,
          ← List.eraseIdx_eq_take_drop_succ]
      have hlen_w : cs.length (cs.wordProd ω) < cs.length (cs.wordProd ω * t) := by
        have hw_eq : cs.wordProd ω = cs.wordProd (ρ.eraseIdx k) := by
          rw [← hmul, ← hρ_eq, mul_assoc, ht.mul_self, mul_one]
        calc cs.length (cs.wordProd ω)
            = cs.length (cs.wordProd (ρ.eraseIdx k)) := by rw [hw_eq]
          _ ≤ (ρ.eraseIdx k).length := cs.length_wordProd_le _
          _ < ρ.length := by rw [← List.length_eraseIdx_add_one hk]; exact Nat.lt_succ_self _
          _ = cs.length (cs.wordProd ω * t) := by rw [← hρ_red.eq, ← hρ_eq]
      omega
    · exact hneg
  obtain ⟨k, hk, heq⟩ := exists_drop_eq_single cs hα ω hneg
  set u := cs.wordProd (ω.drop (k + 1)) with hu
  have hconj : u * t * u⁻¹ = cs.simple (ω[k]'hk) := by
    apply geomRep_injective cs
    apply LinearMap.ext; intro v
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hα.2.2.2,
      map_sub, map_smul, geomRep_apply_inv, heq, ← bform_geomRep cs u α (geomRep cs u⁻¹ v),
      geomRep_apply_inv, heq, geomRep_simple, sigmaEnd_apply, bformLin_apply]
  refine ⟨k, hk, ?_⟩
  have hsplit : cs.wordProd ω = cs.wordProd (ω.take k) * cs.simple (ω[k]'hk) * u := by
    conv_lhs => rw [← List.take_append_drop k ω]
    have hdrop : ω.drop k = (ω[k]'hk) :: ω.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hdrop, wordProd_append, wordProd_cons, mul_assoc]
  have htu : u * t = cs.simple (ω[k]'hk) * u := by
    rw [← hconj, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  rw [hsplit, mul_assoc, mul_assoc, htu, ← mul_assoc (cs.simple _),
    cs.simple_mul_simple_self, one_mul, ← wordProd_append,
    ← List.eraseIdx_eq_take_drop_succ]

/-- **Strong Exchange Property (left version)**: for any word `ω` and reflection `t`,
if `ℓ(t * π ω) < ℓ(π ω)`, then `t * π ω = π (ω.eraseIdx k)` for some `k < ω.length`. -/
theorem strong_exchange_left {ω : List B} {t : W} (ht : cs.IsReflection t)
    (hlt : cs.length (t * cs.wordProd ω) < cs.length (cs.wordProd ω)) :
    ∃ k : ℕ, k < ω.length ∧ t * cs.wordProd ω = cs.wordProd (ω.eraseIdx k) := by
  have hlt' : cs.length (cs.wordProd ω.reverse * t) < cs.length (cs.wordProd ω.reverse) := by
    rw [cs.wordProd_reverse, ← cs.length_inv ((cs.wordProd ω)⁻¹ * t), ← cs.length_inv (cs.wordProd ω)⁻¹]
    simpa [mul_inv_rev, ht.inv] using hlt
  obtain ⟨k, hk, heq⟩ := strong_exchange_right cs ht hlt'
  have hk_lt : k < ω.length := by simpa using hk
  refine ⟨ω.length - 1 - k, by omega, ?_⟩
  have hinv := congrArg (fun x => x⁻¹) heq
  simp only [mul_inv_rev, ht.inv, cs.wordProd_reverse, inv_inv] at hinv
  rw [hinv, ← cs.wordProd_reverse]
  congr 1
  have hrev_erase : ∀ (l : List B) (j : ℕ), j < l.length →
      (l.reverse.eraseIdx j).reverse = l.eraseIdx (l.length - 1 - j) := by
    intro l j hj
    rw [List.eraseIdx_eq_take_drop_succ, List.reverse_append,
      List.take_reverse, List.drop_reverse, List.reverse_reverse, List.reverse_reverse]
    rw [List.eraseIdx_eq_take_drop_succ]
    congr 1
    · congr 1; omega
    · congr 1; omega
  exact hrev_erase ω k hk_lt

/-! ### Deletion, Subword Property, Lifting Property, H2, and H3 -/

/-- Bruhat order (same definition as `OMA.S_mo_353195.BruhatLE`). -/
def BruhatLE' : W → W → Prop :=
  Relation.ReflTransGen fun x y => ∃ t : W, cs.IsReflection t ∧ y = x * t ∧ cs.length x < cs.length y

lemma len_mono' {x y : W} (h : BruhatLE' cs x y) : cs.length x ≤ cs.length y := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step ih =>
    obtain ⟨_, -, -, hlt⟩ := step
    exact Nat.le_trans ih (Nat.le_of_lt hlt)

lemma eq_of_le_of_len_eq' {x y : W} (h : BruhatLE' cs x y) (e : cs.length x = cs.length y) :
    x = y := by
  cases h with
  | refl => rfl
  | tail h step =>
    obtain ⟨_, -, -, hlt⟩ := step
    have := len_mono' cs h
    omega

lemma bruhat_step_left {x : W} {i : B} (h : ¬ cs.IsLeftDescent x i) :
    BruhatLE' cs x (cs.simple i * x) := by
  have hlt : cs.length x < cs.length (cs.simple i * x) := by
    rw [(cs.not_isLeftDescent_iff).mp h]; exact Nat.lt_succ_self _
  refine Relation.ReflTransGen.tail Relation.ReflTransGen.refl
    ⟨x⁻¹ * cs.simple i * x, ?_, by group, hlt⟩
  simpa [mul_assoc] using (cs.isReflection_simple i).conj x⁻¹

/-- **Deletion Property**: any non-reduced word contains a pair of indices whose removal
preserves the word product. -/
lemma deletion : ∀ (ω : List B), ¬ cs.IsReduced ω →
    ∃ σ : List B, List.Sublist σ ω ∧ σ.length < ω.length ∧ cs.wordProd σ = cs.wordProd ω := by
  intro ω
  induction ω with
  | nil =>
    intro h
    exact absurd (by simp [CoxeterSystem.IsReduced] : cs.IsReduced []) h
  | cons a ω' ih =>
    intro h
    by_cases hred : cs.IsReduced ω'
    · have hlt : cs.length (cs.simple a * cs.wordProd ω') < cs.length (cs.wordProd ω') := by
        have h1 : cs.length (cs.wordProd (a :: ω')) < (a :: ω').length :=
          Nat.lt_of_le_of_ne (cs.length_wordProd_le _) h
        rw [wordProd_cons, List.length_cons, ← hred.eq] at h1
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (cs.length_simple_mul_ne _ _)
      obtain ⟨k, hk, heq⟩ := strong_exchange_left cs (cs.isReflection_simple a) hlt
      refine ⟨ω'.eraseIdx k, List.Sublist.cons a (List.eraseIdx_sublist ω' k), ?_, ?_⟩
      · rw [List.length_cons, ← List.length_eraseIdx_add_one hk]; omega
      · rw [wordProd_cons, heq]
    · obtain ⟨σ', hsub', hlen', hprod'⟩ := ih hred
      exact ⟨a :: σ', List.Sublist.cons_cons a hsub', by simp [hlen'], by simp [wordProd_cons, hprod']⟩

/-- Every word contains a reduced sublist with the same product. -/
lemma exists_reduced_sublist (ω : List B) :
    ∃ σ : List B, List.Sublist σ ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = cs.wordProd ω := by
  induction hn : ω.length using Nat.strong_induction_on generalizing ω with
  | h n ih =>
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl _, hred, rfl⟩
    · obtain ⟨σ', hsub', hlen', hprod'⟩ := deletion cs ω hred
      obtain ⟨σ, hsub, hred', hprod⟩ := ih σ'.length (by omega) σ' rfl
      exact ⟨σ, hsub.trans hsub', hred', hprod.trans hprod'⟩

/-- **Subword property (forward direction)**: if `u ≤ v` in Bruhat order, then every reduced
word for `v` has a reduced subword with product `u`. -/
lemma exists_reduced_sublist_of_bruhatLE {u v : W} (huv : BruhatLE' cs u v) :
    ∀ ω : List B, cs.IsReduced ω → cs.wordProd ω = v →
      ∃ σ : List B, List.Sublist σ ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = u := by
  induction huv with
  | refl =>
    intro ω hω heq
    exact ⟨ω, List.Sublist.refl _, hω, heq⟩
  | tail h step ih =>
    rename_i x y
    obtain ⟨t, ht, hmul, hlt⟩ := step
    intro ω hω heq
    have hlt' : cs.length (cs.wordProd ω * t) < cs.length (cs.wordProd ω) := by
      have hx : cs.wordProd ω * t = x := by rw [heq, hmul, mul_assoc, ht.mul_self, mul_one]
      rw [hx, heq]; exact hlt
    obtain ⟨k, _, hker⟩ := strong_exchange_right cs ht hlt'
    have hx_eq : cs.wordProd (ω.eraseIdx k) = x := by
      rw [← hker, heq, hmul, mul_assoc, ht.mul_self, mul_one]
    obtain ⟨ρ, hρ_sub, hρ_red, hρ_eq⟩ := exists_reduced_sublist cs (ω.eraseIdx k)
    obtain ⟨σ, hσ_sub, hσ_red, hσ_eq⟩ := ih ρ hρ_red (hρ_eq.trans hx_eq)
    exact ⟨σ, (hσ_sub.trans hρ_sub).trans (List.eraseIdx_sublist ω k), hσ_red, hσ_eq⟩

/-- **Subword property (converse)**: every subword of a reduced word is Bruhat-below the word. -/
lemma bruhatLE_of_sublist :
    ∀ (n : ℕ) (ω : List B), ω.length = n → cs.IsReduced ω →
      ∀ σ : List B, List.Sublist σ ω → BruhatLE' cs (cs.wordProd σ) (cs.wordProd ω) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ω hlen hω σ hσ
    cases ω with
    | nil =>
      cases hσ
      exact Relation.ReflTransGen.refl
    | cons i ω' =>
      have hω'_len : ω'.length < n := by simp at hlen; omega
      have hω'_red : cs.IsReduced ω' := by simpa using hω.drop 1
      have hnot_ω' : ¬ cs.IsLeftDescent (cs.wordProd ω') i := by
        rw [cs.not_isLeftDescent_iff, ← wordProd_cons, hω.eq, List.length_cons, ← hω'_red.eq]
      have htop : BruhatLE' cs (cs.wordProd ω') (cs.wordProd (i :: ω')) := by
        rw [wordProd_cons]; exact bruhat_step_left cs hnot_ω'
      cases hσ with
      | cons _ hσ' =>
        exact Relation.ReflTransGen.trans (ih ω'.length hω'_len ω' rfl hω'_red σ hσ') htop
      | cons_cons _ hσ' =>
        rename_i σ'
        by_cases hdesc : cs.IsLeftDescent (cs.wordProd σ') i
        · -- `s_i * π σ' < π σ'`, so `s_i * π σ'` is a subword of `σ'`, hence of `ω'`!
          obtain ⟨τ, hτ_sub, _, hτ_eq⟩ := exists_reduced_sublist cs σ'
          have hlt' : cs.length (cs.simple i * cs.wordProd τ) < cs.length (cs.wordProd τ) := by
            rw [hτ_eq]; exact hdesc
          obtain ⟨k, _, hker⟩ := strong_exchange_left cs (cs.isReflection_simple i) hlt'
          have hsub_ω' : List.Sublist (τ.eraseIdx k) ω' :=
            ((List.eraseIdx_sublist τ k).trans hτ_sub).trans hσ'
          have heq : cs.wordProd (i :: σ') = cs.wordProd (τ.eraseIdx k) := by
            rw [wordProd_cons, ← hτ_eq, hker]
          rw [heq]
          exact Relation.ReflTransGen.trans
            (ih ω'.length hω'_len ω' rfl hω'_red (τ.eraseIdx k) hsub_ω') htop
        · -- `¬ IsLeftDescent (π σ') i` and `¬ IsLeftDescent (π ω') i`
          -- Prove `∀ x y, BruhatLE' cs x y → ℓ(y) ≤ ω'.length → ¬ IsLeftDescent x i → ¬ IsLeftDescent y i → BruhatLE' cs (s_i x) (s_i y)`
          have hmul : ∀ (m : ℕ) (x y : W), cs.length y = m → m ≤ ω'.length →
              BruhatLE' cs x y → ¬ cs.IsLeftDescent x i → ¬ cs.IsLeftDescent y i →
              BruhatLE' cs (cs.simple i * x) (cs.simple i * y) := by
            intro m
            induction m using Nat.strong_induction_on with
            | h m ihm =>
              intro x y hy hm hxy hx hy_nd
              cases hxy with
              | refl => exact Relation.ReflTransGen.refl
              | tail hxz step =>
                rename_i z
                obtain ⟨t, ht, hz_eq, hlt_zy⟩ := step
                have hz_lt : cs.length z < m := by rw [← hy]; exact hlt_zy
                by_cases hz_d : cs.IsLeftDescent z i
                · -- `z` has left descent `i`, so `s_i * x ≤ z` by outer IH on a reduced word for `z`!
                  obtain ⟨ρ', hρ'_red, hρ'_eq⟩ := cs.exists_isReduced (cs.simple i * z)
                  have hρ_len : (i :: ρ').length = cs.length z := by
                    rw [List.length_cons, ← hρ'_red.eq, ← hρ'_eq]
                    exact (cs.isLeftDescent_iff).mp hz_d
                  have hρ_eq : cs.wordProd (i :: ρ') = z := by
                    rw [wordProd_cons, ← hρ'_eq, cs.simple_mul_simple_cancel_left]
                  have hρ_red : cs.IsReduced (i :: ρ') := by
                    rw [CoxeterSystem.IsReduced, hρ_eq, hρ_len]
                  obtain ⟨τ, hτ_sub, hτ_red, hτ_eq⟩ :=
                    exists_reduced_sublist_of_bruhatLE cs hxz (i :: ρ') hρ_red hρ_eq
                  have hτ_sub' : List.Sublist τ ρ' := by
                    cases hτ_sub with
                    | cons _ h => exact h
                    | cons_cons _ h =>
                      rename_i τ'
                      exfalso
                      apply hx
                      rw [← hτ_eq, wordProd_cons, CoxeterSystem.IsLeftDescent,
                        cs.simple_mul_simple_cancel_left, ← wordProd_cons, hτ_red.eq,
                        List.length_cons]
                      exact Nat.lt_of_le_of_lt (cs.length_wordProd_le _) (Nat.lt_succ_self _)
                  have hle_z : BruhatLE' cs (cs.simple i * x) z := by
                    have h1 := ih (i :: ρ').length (by omega) (i :: ρ') rfl hρ_red (i :: τ)
                      (List.Sublist.cons_cons i hτ_sub')
                    simpa [wordProd_cons, hτ_eq, hρ_eq] using h1
                  have hzy : BruhatLE' cs z y :=
                    Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨t, ht, hz_eq, hlt_zy⟩
                  exact Relation.ReflTransGen.trans hle_z
                    (Relation.ReflTransGen.trans hzy (bruhat_step_left cs hy_nd))
                · -- `z` does NOT have left descent `i`
                  have h1 := ihm (cs.length z) hz_lt x z rfl (by omega) hxz hx hz_d
                  have hstep' : cs.length (cs.simple i * z) < cs.length (cs.simple i * y) := by
                    rw [(cs.not_isLeftDescent_iff).mp hz_d, (cs.not_isLeftDescent_iff).mp hy_nd]
                    omega
                  exact Relation.ReflTransGen.tail h1
                    ⟨t, ht, by rw [hz_eq, mul_assoc], hstep'⟩
          have hle' := ih ω'.length hω'_len ω' rfl hω'_red σ' hσ'
          rw [wordProd_cons, wordProd_cons]
          exact hmul (cs.length (cs.wordProd ω')) (cs.wordProd σ') (cs.wordProd ω')
            rfl (cs.length_wordProd_le _) hle' hdesc hnot_ω'

/-- **Left Lifting Property**: if `u ≤ v`, `¬ IsLeftDescent u i`, and `IsLeftDescent v i`,
then `s_i * u ≤ v` and `u ≤ s_i * v`. -/
theorem lifting_left {u v : W} {i : B} (huv : BruhatLE' cs u v)
    (hu : ¬ cs.IsLeftDescent u i) (hv : cs.IsLeftDescent v i) :
    BruhatLE' cs (cs.simple i * u) v ∧ BruhatLE' cs u (cs.simple i * v) := by
  obtain ⟨ω', hω'_red, hω'_eq⟩ := cs.exists_isReduced (cs.simple i * v)
  have hω_len : (i :: ω').length = cs.length v := by
    rw [List.length_cons, ← hω'_red.eq, ← hω'_eq]
    exact (cs.isLeftDescent_iff).mp hv
  have hω_eq : cs.wordProd (i :: ω') = v := by
    rw [wordProd_cons, ← hω'_eq, cs.simple_mul_simple_cancel_left]
  have hω_red : cs.IsReduced (i :: ω') := by
    rw [CoxeterSystem.IsReduced, hω_eq, hω_len]
  obtain ⟨σ, hσ_sub, hσ_red, hσ_eq⟩ :=
    exists_reduced_sublist_of_bruhatLE cs huv (i :: ω') hω_red hω_eq
  have hσ_sub' : List.Sublist σ ω' := by
    cases hσ_sub with
    | cons _ h => exact h
    | cons_cons _ h =>
      rename_i σ'
      exfalso
      apply hu
      rw [← hσ_eq, wordProd_cons, CoxeterSystem.IsLeftDescent,
        cs.simple_mul_simple_cancel_left, ← wordProd_cons, hσ_red.eq, List.length_cons]
      exact Nat.lt_of_le_of_lt (cs.length_wordProd_le _) (Nat.lt_succ_self _)
  constructor
  · have h1 := bruhatLE_of_sublist cs (i :: ω').length (i :: ω') rfl hω_red (i :: σ)
      (List.Sublist.cons_cons i hσ_sub')
    simpa [wordProd_cons, hσ_eq, hω_eq] using h1
  · have h1 := bruhatLE_of_sublist cs ω'.length ω' rfl hω'_red σ hσ_sub'
    simpa [hσ_eq, hω'_eq] using h1

/-- **Diamond Property (Björner–Brenti Lemma 2.7.3)**: if `a ≤ a'` and `ℓ(a') = ℓ(a) + 2`,
then there exist two distinct elements `x ≠ y` of length `ℓ(a) + 1` in `(a, a')`. -/
theorem diamond :
    ∀ (n : ℕ) (a a' : W), cs.length a' = n → BruhatLE' cs a a' →
      cs.length a' = cs.length a + 2 →
      ∃ x y : W, x ≠ y ∧ BruhatLE' cs a x ∧ BruhatLE' cs x a' ∧
        BruhatLE' cs a y ∧ BruhatLE' cs y a' ∧
        cs.length x = cs.length a + 1 ∧ cs.length y = cs.length a + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a a' ha' hle hlen
    have hne1 : a' ≠ 1 := by
      intro h; rw [h, cs.length_one] at hlen; omega
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne1
    have hlen_sa' : cs.length (cs.simple i * a') = cs.length a + 1 := by
      have := (cs.isLeftDescent_iff).mp hi; omega
    have hle_sa' : BruhatLE' cs (cs.simple i * a') a' := by
      have hnd : ¬ cs.IsLeftDescent (cs.simple i * a') i := by
        rwa [← cs.isLeftDescent_iff_not_isLeftDescent_mul]
      simpa using bruhat_step_left cs hnd
    by_cases ha_d : cs.IsLeftDescent a i
    · -- Case 2: `s_i * a < a`
      have hlen_sa : cs.length (cs.simple i * a) + 1 = cs.length a :=
        (cs.isLeftDescent_iff).mp ha_d
      have hsa_le_a' : BruhatLE' cs (cs.simple i * a) a' := by
        have hnd : ¬ cs.IsLeftDescent (cs.simple i * a) i := by
          rwa [← cs.isLeftDescent_iff_not_isLeftDescent_mul]
        have h1 : BruhatLE' cs (cs.simple i * a) a := by
          simpa using bruhat_step_left cs hnd
        exact Relation.ReflTransGen.trans h1 hle
      have hnd_sa : ¬ cs.IsLeftDescent (cs.simple i * a) i := by
        rwa [← cs.isLeftDescent_iff_not_isLeftDescent_mul]
      have hsa_le_sa' : BruhatLE' cs (cs.simple i * a) (cs.simple i * a') :=
        (lifting_left cs hsa_le_a' hnd_sa hi).2
      have hlt_sa' : cs.length (cs.simple i * a') < n := by omega
      obtain ⟨x₀, y₀, hxy0, hax0, hx0a', hay0, hy0a', hlen_x0, hlen_y0⟩ :=
        ih (cs.length (cs.simple i * a')) hlt_sa' (cs.simple i * a) (cs.simple i * a')
          rfl hsa_le_sa' (by omega)
      -- Helper: if `z ∈ (s_i * a, s_i * a')` has `ℓ(z) = ℓ(a)` and `z ≠ a`,
      -- then `s_i * z` has length `ℓ(a) + 1` and lies in `(a, a')`.
      have hlift_mid : ∀ z : W, BruhatLE' cs (cs.simple i * a) z →
          BruhatLE' cs z (cs.simple i * a') → cs.length z = cs.length a → z ≠ a →
          BruhatLE' cs a (cs.simple i * z) ∧ BruhatLE' cs (cs.simple i * z) a' ∧
            cs.length (cs.simple i * z) = cs.length a + 1 := by
        intro z h1 h2 hlz hzne
        have hnd_z : ¬ cs.IsLeftDescent z i := by
          intro hzd
          have hl_sz : cs.length (cs.simple i * z) = cs.length (cs.simple i * a) := by
            have := (cs.isLeftDescent_iff).mp hzd; omega
          have hle_sz : BruhatLE' cs (cs.simple i * a) (cs.simple i * z) :=
            (lifting_left cs h1 hnd_sa hzd).2
          have heq_sz := eq_of_le_of_len_eq' cs hle_sz hl_sz.symm
          exact hzne (by
            have := congrArg (cs.simple i * ·) heq_sz
            simpa using this.symm)
        have hlen_sz : cs.length (cs.simple i * z) = cs.length a + 1 := by
          rw [(cs.not_isLeftDescent_iff).mp hnd_z, hlz]
        have hza' : BruhatLE' cs z a' := Relation.ReflTransGen.trans h2 hle_sa'
        have hsza' : BruhatLE' cs (cs.simple i * z) a' := (lifting_left cs hza' hnd_z hi).1
        have hsz_d : cs.IsLeftDescent (cs.simple i * z) i :=
          (cs.isLeftDescent_iff_not_isLeftDescent_mul).mpr (by simpa using hnd_z)
        have hsa_sz : BruhatLE' cs (cs.simple i * a) (cs.simple i * z) :=
          Relation.ReflTransGen.trans h1 (bruhat_step_left cs hnd_z)
        have ha_sz : BruhatLE' cs a (cs.simple i * z) := by
          simpa using (lifting_left cs hsa_sz hnd_sa hsz_d).1
        exact ⟨ha_sz, hsza', hlen_sz⟩
      by_cases hx0a : x₀ = a
      · -- `x₀ = a`, so `y₀ ≠ a`. Take `x = s_i * y₀`, `y = s_i * a'`.
        have hy0a : y₀ ≠ a := fun h => hxy0 (hx0a.trans h.symm)
        obtain ⟨h1, h2, h3⟩ := hlift_mid y₀ hay0 hy0a' (by omega) hy0a
        have hne : cs.simple i * y₀ ≠ cs.simple i * a' := fun h => by
          have := congrArg (cs.simple i * ·) h
          simp only [cs.simple_mul_simple_cancel_left] at this
          rw [this] at hlen_y0; omega
        exact ⟨cs.simple i * y₀, cs.simple i * a', hne, h1, h2,
          by rwa [← hx0a], hle_sa', h3, hlen_sa'⟩
      · by_cases hy0a : y₀ = a
        · -- `y₀ = a`, so `x₀ ≠ a`. Take `x = s_i * x₀`, `y = s_i * a'`.
          obtain ⟨h1, h2, h3⟩ := hlift_mid x₀ hax0 hx0a' (by omega) hx0a
          have hne : cs.simple i * x₀ ≠ cs.simple i * a' := fun h => by
            have := congrArg (cs.simple i * ·) h
            simp only [cs.simple_mul_simple_cancel_left] at this
            rw [this] at hlen_x0; omega
          exact ⟨cs.simple i * x₀, cs.simple i * a', hne, h1, h2,
            by rwa [← hy0a], hle_sa', h3, hlen_sa'⟩
        · -- Neither equals `a`. Take `x = s_i * x₀`, `y = s_i * y₀`.
          obtain ⟨h1, h2, h3⟩ := hlift_mid x₀ hax0 hx0a' (by omega) hx0a
          obtain ⟨h4, h5, h6⟩ := hlift_mid y₀ hay0 hy0a' (by omega) hy0a
          have hne : cs.simple i * x₀ ≠ cs.simple i * y₀ := fun h => by
            have := congrArg (cs.simple i * ·) h
            simp only [cs.simple_mul_simple_cancel_left] at this
            exact hxy0 this
          exact ⟨cs.simple i * x₀, cs.simple i * y₀, hne, h1, h2, h4, h5, h3, h6⟩
    · -- Case 1: `¬ IsLeftDescent a i`, so `s_i * a` and `s_i * a'` are two distinct elements!
      obtain ⟨hsa_a', ha_sa'⟩ := lifting_left cs hle ha_d hi
      have hlen_sa : cs.length (cs.simple i * a) = cs.length a + 1 :=
        (cs.not_isLeftDescent_iff).mp ha_d
      have hne : cs.simple i * a ≠ cs.simple i * a' := fun h => by
        have := congrArg (cs.simple i * ·) h
        simp only [cs.simple_mul_simple_cancel_left] at this
        rw [this] at hlen; omega
      exact ⟨cs.simple i * a, cs.simple i * a', hne, bruhat_step_left cs ha_d, hsa_a',
        ha_sa', hle_sa', hlen_sa, hlen_sa'⟩

/-- **Chain Property (`H2`)**: between comparable elements of different length there is an
element covering the lower one. -/
theorem chain_property (a a' : W) (h : BruhatLE' cs a a') (hlt : cs.length a < cs.length a') :
    ∃ w : W, BruhatLE' cs a w ∧ BruhatLE' cs w a' ∧ cs.length w = cs.length a + 1 := by
  induction hn : cs.length a' using Nat.strong_induction_on generalizing a a' with
  | h n ih =>
    have hne1 : a' ≠ 1 := by intro h1; rw [h1, cs.length_one] at hlt; omega
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne1
    have hlen_sa' : cs.length (cs.simple i * a') + 1 = cs.length a' :=
      (cs.isLeftDescent_iff).mp hi
    have hle_sa' : BruhatLE' cs (cs.simple i * a') a' := by
      have hnd : ¬ cs.IsLeftDescent (cs.simple i * a') i := by
        rwa [← cs.isLeftDescent_iff_not_isLeftDescent_mul]
      simpa using bruhat_step_left cs hnd
    by_cases ha_d : cs.IsLeftDescent a i
    · have hnd_sa : ¬ cs.IsLeftDescent (cs.simple i * a) i := by
        rwa [← cs.isLeftDescent_iff_not_isLeftDescent_mul]
      have hsa_a : BruhatLE' cs (cs.simple i * a) a := by
        simpa using bruhat_step_left cs hnd_sa
      have hsa_sa' : BruhatLE' cs (cs.simple i * a) (cs.simple i * a') :=
        (lifting_left cs (Relation.ReflTransGen.trans hsa_a h) hnd_sa hi).2
      have hlen_sa : cs.length (cs.simple i * a) + 1 = cs.length a :=
        (cs.isLeftDescent_iff).mp ha_d
      obtain ⟨w₀, h1, h2, h3⟩ := ih (cs.length (cs.simple i * a')) (by omega)
        (cs.simple i * a) (cs.simple i * a') hsa_sa' (by omega) rfl
      by_cases hw0 : w₀ = a
      · have hlen_eq : cs.length a + 1 = cs.length a' ∨ cs.length a + 1 < cs.length a' := by omega
        rcases hlen_eq with heq | hlt'
        · exact ⟨a', h, Relation.ReflTransGen.refl, heq.symm⟩
        · obtain ⟨w, h1', h2', h3'⟩ := ih (cs.length (cs.simple i * a')) (by omega)
            a (cs.simple i * a') (by rwa [← hw0]) (by omega) rfl
          exact ⟨w, h1', Relation.ReflTransGen.trans h2' hle_sa', h3'⟩
      · have hnd_w0 : ¬ cs.IsLeftDescent w₀ i := by
          intro hwd
          have hle_sw0 := (lifting_left cs h1 hnd_sa hwd).2
          have hl_sw0 : cs.length (cs.simple i * a) = cs.length (cs.simple i * w₀) := by
            have := (cs.isLeftDescent_iff).mp hwd; omega
          have heq := eq_of_le_of_len_eq' cs hle_sw0 hl_sw0
          exact hw0 (by have := congrArg (cs.simple i * ·) heq; simpa using this.symm)
        have hlen_sw0 : cs.length (cs.simple i * w₀) = cs.length a + 1 := by
          rw [(cs.not_isLeftDescent_iff).mp hnd_w0, h3, hlen_sa]
        have hsw0_d : cs.IsLeftDescent (cs.simple i * w₀) i :=
          (cs.isLeftDescent_iff_not_isLeftDescent_mul).mpr (by simpa using hnd_w0)
        have ha_sw0 : BruhatLE' cs a (cs.simple i * w₀) := by
          simpa using (lifting_left cs (Relation.ReflTransGen.trans h1 (bruhat_step_left cs hnd_w0))
            hnd_sa hsw0_d).1
        have hsw0_a' : BruhatLE' cs (cs.simple i * w₀) a' :=
          (lifting_left cs (Relation.ReflTransGen.trans h2 hle_sa') hnd_w0 hi).1
        exact ⟨cs.simple i * w₀, ha_sw0, hsw0_a', hlen_sw0⟩
    · exact ⟨cs.simple i * a, bruhat_step_left cs ha_d, (lifting_left cs h ha_d hi).1,
        (cs.not_isLeftDescent_iff).mp ha_d⟩

/-- **Main theorem (`H3`)**: every open Bruhat interval of rank ≥ 2 contains two incomparable
elements. -/
theorem h3_proof (a a' : W) (h : BruhatLE' cs a a') (hlen : cs.length a + 2 ≤ cs.length a') :
    ∃ x y : W,
      (BruhatLE' cs a x ∧ x ≠ a ∧ BruhatLE' cs x a' ∧ x ≠ a') ∧
      (BruhatLE' cs a y ∧ y ≠ a ∧ BruhatLE' cs y a' ∧ y ≠ a') ∧
      ¬ BruhatLE' cs x y ∧ ¬ BruhatLE' cs y x := by
  obtain ⟨c, hac, hca', hlc⟩ := chain_property cs a a' h (by omega)
  obtain ⟨b, hcb, hba', hlb⟩ := chain_property cs c a' hca' (by omega)
  obtain ⟨x, y, hxy, hax, hxb, hay, hyb, hlx, hly⟩ :=
    diamond cs (cs.length b) a b rfl (Relation.ReflTransGen.trans hac hcb) (by omega)
  refine ⟨x, y,
    ⟨hax, fun heq => by rw [heq] at hlx; omega, Relation.ReflTransGen.trans hxb hba',
      fun heq => by rw [heq] at hlx; omega⟩,
    ⟨hay, fun heq => by rw [heq] at hly; omega, Relation.ReflTransGen.trans hyb hba',
      fun heq => by rw [heq] at hly; omega⟩,
    fun h1 => hxy (eq_of_le_of_len_eq' cs h1 (by omega)),
    fun h1 => hxy (eq_of_le_of_len_eq' cs h1 (by omega)).symm⟩

end GeomRep

end OMA.H3Dev

theorem OMA.solution : OMA.R_mo_353195_R1.H3 := by
  intro B M W _ cs a a' h hlen
  obtain ⟨x, y, hx, hy, hxy, hyx⟩ := OMA.H3Dev.h3_proof cs a a' h hlen
  exact ⟨x, hx, y, hy, hxy, hyx⟩