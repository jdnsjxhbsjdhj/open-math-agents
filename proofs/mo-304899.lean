import OMAStatements.S_mo_304899
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_304899

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma chi_mul (a b : F) : chi F (a * b) = chi F a * chi F b := by
  unfold chi
  rw [map_mul, Int.cast_mul]
lemma chi_zero : chi F 0 = 0 := by simp [chi]
lemma chi_one : chi F 1 = 1 := by simp [chi]
lemma chi_sq {a : F} (h : a ≠ 0) : chi F a * chi F a = 1 := by
  have := quadraticChar_sq_one h
  unfold chi
  rw [← pow_two]
  exact_mod_cast this
lemma chi_sum (hF : ringChar F ≠ 2) : ∑ a : F, chi F a = 0 := by
  have := quadraticChar_sum_zero hF
  unfold chi
  exact_mod_cast this
lemma chi_eq {x y z : F} (hz : z ≠ 0) (h : x = y * (z * z)) : chi F x = chi F y := by
  rw [h, chi_mul, chi_mul, chi_sq hz, mul_one]

lemma V_hom (φ : V F) (t : F) (w : F × F) : φ.1 (t • w) = chi F t * φ.1 w := φ.2 t w

lemma V_zero (φ : V F) : φ.1 0 = 0 := by
  have := V_hom φ 0 0
  simpa [chi_zero] using this

noncomputable def Tm : V F →ₗ[ℂ] V F where
  toFun φ := ⟨fun v => ∑ w : F × F, if det2 F v w = 1 then φ.1 w else 0, by
    intro t v
    by_cases ht : t = 0
    · subst ht
      simp [det2, chi_zero]
    · simp only [Finset.mul_sum]
      refine Fintype.sum_equiv (MulAction.toPerm (Units.mk0 t ht)) _ _ fun w => ?_
      have h1 : (MulAction.toPerm (Units.mk0 t ht)) w = t • w := rfl
      have h2 : det2 F (t • v) w = det2 F v (t • w) := by simp [det2]; ring
      rw [h1, h2, V_hom φ t w]
      split_ifs
      · rw [← mul_assoc, chi_sq ht, one_mul]
      · simp⟩
  map_add' φ ψ := by
    ext v
    simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  map_smul' c φ := by
    ext v
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp

noncomputable def R (g : Matrix (Fin 2) (Fin 2) F) : V F →ₗ[ℂ] V F where
  toFun φ := ⟨fun v => φ.1 (act F g v), by
    intro t v
    have : act F g (t • v) = t • act F g v := by
      ext <;> simp [act] <;> ring
    show φ.1 _ = _
    rw [this, V_hom]⟩
  map_add' φ ψ := by ext v; rfl
  map_smul' c φ := by ext v; rfl

lemma R_apply (g : Matrix (Fin 2) (Fin 2) F) (φ : V F) (v : F × F) :
    (R g φ).1 v = φ.1 (act F g v) := rfl

lemma Tm_line (φ : V F) (v w0 : F × F) (h0 : det2 F v w0 = 1) :
    (Tm φ).1 v = ∑ y : F, φ.1 (w0 + y • v) := by
  show (∑ w : F × F, if det2 F v w = 1 then φ.1 w else 0) = _
  rw [← Finset.sum_filter]
  have key : ∀ w, det2 F v w = 1 → w0 + det2 F w w0 • v = w := by
    intro w h
    simp only [det2] at h h0
    ext <;> simp [det2]
    · linear_combination w.1 * h0 - w0.1 * h
    · linear_combination w.2 * h0 - w0.2 * h
  refine Finset.sum_nbij' (fun w => det2 F w w0) (fun y => w0 + y • v) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro y _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [det2] at h0
    simp [det2]
    linear_combination h0
  · intro w hw
    exact key w (by simpa using hw)
  · intro y _
    simp only [det2] at h0
    simp [det2]
    linear_combination y * h0
  · intro w hw
    rw [key w (by simpa using hw)]

lemma Tm_sq (hF : ringChar F ≠ 2) (φ : V F) (v : F × F) :
    (Tm (Tm φ)).1 v = chi F (-1) * (Fintype.card F : ℂ) * φ.1 v := by
  by_cases hv : v = 0
  · subst hv; rw [V_zero, V_zero, mul_zero]
  obtain ⟨w0, h0⟩ : ∃ w0, det2 F v w0 = 1 := by
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      exact ⟨(-v.2⁻¹, 0), by simp [det2, h2]⟩
    · exact ⟨(0, v.1⁻¹), by simp [det2, h1]⟩
  rw [Tm_line _ v w0 h0]
  have h1 : ∀ y : F, (Tm φ).1 (w0 + y • v) = ∑ z : F, φ.1 (-v + z • (w0 + y • v)) := by
    intro y
    apply Tm_line
    simp only [det2] at h0
    simp [det2]
    linear_combination h0
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ z : F, ∑ y : F, φ.1 (-v + z • (w0 + y • v)) =
      (if z = 0 then chi F (-1) * (Fintype.card F : ℂ) * φ.1 v else 0)
        + chi F z * ∑ y : F, φ.1 (w0 + y • v) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have := V_hom φ (-1) v
      rw [neg_one_smul] at this
      simp [chi_zero, this]
      ring
    · rw [if_neg hz, zero_add, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight z⁻¹) _ _ fun y => ?_
      rw [← V_hom]
      refine congrArg φ.1 ?_
      ext <;> simp <;> field_simp <;> ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul, chi_sum hF]
  simp

lemma Tm_comm (g : Matrix (Fin 2) (Fin 2) F) (hg : g.det = 1) : Tm ∘ₗ R g = R g ∘ₗ Tm := by
  ext φ v
  show (∑ w : F × F, if det2 F v w = 1 then φ.1 (act F g w) else 0) =
    ∑ w : F × F, if det2 F (act F g v) w = 1 then φ.1 w else 0
  rw [Matrix.det_fin_two] at hg
  have hd : ∀ v w, det2 F (act F g v) (act F g w) = det2 F v w := by
    intro v w
    simp only [det2, act]
    linear_combination (v.1 * w.2 - v.2 * w.1) * hg
  have hi : Function.Injective (act F g) := by
    intro v w h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [act] at h1 h2
    ext
    · linear_combination g 1 1 * h1 - g 1 0 * h2 - (v.1 - w.1) * hg
    · linear_combination g 0 0 * h2 - g 0 1 * h1 - (v.2 - w.2) * hg
  refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hi) _ _ fun w => ?_
  rw [hd]

def rep : Option F → F × F
  | none => (1, 0)
  | some s => (s, 1)

noncomputable def E : V F ≃ₗ[ℂ] (Option F → ℂ) where
  toFun φ i := φ.1 (rep i)
  map_add' φ ψ := by ext i; rfl
  map_smul' c φ := by ext i; rfl
  invFun c := ⟨fun w => if w.2 = 0 then chi F w.1 * c none else chi F w.2 * c (some (w.1 / w.2)), by
    intro t w
    by_cases ht : t = 0
    · subst ht; simp [chi_zero]
    · by_cases hw : w.2 = 0
      · simp [hw, chi_mul, mul_assoc]
      · simp [hw, ht, chi_mul, mul_assoc, mul_div_mul_left]⟩
  left_inv φ := by
    ext w
    show (if w.2 = 0 then chi F w.1 * φ.1 (1, 0) else chi F w.2 * φ.1 (w.1 / w.2, 1)) = φ.1 w
    split_ifs with h
    · rw [← V_hom]
      refine congrArg φ.1 ?_
      ext <;> simp [h]
    · rw [← V_hom]
      refine congrArg φ.1 ?_
      ext <;> simp
      field_simp
  right_inv c := by
    ext i
    cases i <;> simp [rep, chi_one]

lemma E_none (w : F × F) :
    (E.symm (Pi.single none 1 : Option F → ℂ)).1 w = if w.2 = 0 then chi F w.1 else 0 := by
  show (if w.2 = 0 then chi F w.1 * _ else chi F w.2 * _) = _
  split_ifs <;> simp

lemma E_some (s : F) (w : F × F) :
    (E.symm (Pi.single (some s) 1 : Option F → ℂ)).1 w = if w.1 = s * w.2 then chi F w.2 else 0 := by
  show (if w.2 = 0 then chi F w.1 * _ else chi F w.2 * _) = _
  by_cases h : w.2 = 0
  · simp [h, chi_zero]
  · rw [if_neg h]
    by_cases h' : w.1 = s * w.2
    · have : w.1 / w.2 = s := by rw [h']; field_simp
      rw [this, if_pos h']; simp
    · have : w.1 / w.2 ≠ s := fun hh => h' (by rw [← hh]; field_simp)
      rw [if_neg h', Pi.single_eq_of_ne (by simpa using this), mul_zero]

lemma tr (A : V F →ₗ[ℂ] V F) : LinearMap.trace ℂ (V F) A =
    (A (E.symm (Pi.single none 1))).1 (1, 0) +
      ∑ s : F, (A (E.symm (Pi.single (some s) 1))).1 (s, 1) := by
  haveI : FiniteDimensional ℂ (V F) := Module.Finite.equiv (E (F := F)).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun (E (F := F))), Matrix.trace,
    Fintype.sum_option]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  rfl

lemma tr_T (g : Matrix (Fin 2) (Fin 2) F) : LinearMap.trace ℂ (V F) (Tm ∘ₗ R g) =
    (∑ y : F, if y * g 0 1 + g 1 1 = 0 then chi F (y * g 0 0 + g 1 0) else 0) +
      ∑ s : F, ∑ y : F, if (s * y - 1) * g 0 0 + y * g 1 0 = s * ((s * y - 1) * g 0 1 + y * g 1 1)
        then chi F ((s * y - 1) * g 0 1 + y * g 1 1) else 0 := by
  rw [tr]
  congr 1
  · rw [LinearMap.comp_apply, Tm_line _ _ (0, 1) (by simp [det2])]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [R_apply, E_none]
    simp [act]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.comp_apply, Tm_line _ _ (-1, 0) (by simp [det2])]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [R_apply, E_some]
    have : (-1 : F) + y * s = s * y - 1 := by ring
    simp [act, this]

lemma tr_u (b : F) : LinearMap.trace ℂ (V F) (Tm ∘ₗ R !![1, b; 0, 1]) =
    (Fintype.card F : ℂ) * chi F (-b) := by
  rw [tr_T]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, zero_add, neg_zero, chi_zero, one_ne_zero, if_false, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    intro h
    exact one_ne_zero (α := F) (by linear_combination -h)
  have h1 : (∑ y : F, if y * b + 1 = 0 then chi F y else 0) = chi F (-b) := by
    rw [Finset.sum_eq_single (-b⁻¹)]
    · rw [if_pos (by field_simp; ring)]
      exact chi_eq (inv_ne_zero hb) (by field_simp)
    · intro y _ hy
      rw [if_neg]
      intro h
      apply hy
      field_simp
      linear_combination h
    · simp
  have h2 : ∀ s : F, (∑ y : F, if s * y - 1 = s * ((s * y - 1) * b + y)
      then chi F ((s * y - 1) * b + y) else 0) = if s = 0 then 0 else chi F (-b) := by
    intro s
    by_cases hs : s = 0
    · subst hs; simp
    rw [if_neg hs, Finset.sum_eq_single ((1 - (s * b)⁻¹) / s)]
    · rw [if_pos (by field_simp; ring)]
      exact chi_eq (inv_ne_zero (mul_ne_zero hs hb)) (by field_simp; ring)
    · intro y _ hy
      rw [if_neg]
      intro h
      apply hy
      field_simp
      linear_combination -h
    · simp
  rw [h1]
  simp only [h2]
  have h3 : ∀ s : F, (if s = 0 then (0 : ℂ) else chi F (-b)) =
      chi F (-b) - if s = 0 then chi F (-b) else 0 := by
    intro s; split_ifs <;> simp
  simp only [h3, Finset.sum_sub_distrib]
  simp

lemma tr_d (hF : ringChar F ≠ 2) (a : F) (ha : a ≠ 0) (ha2 : a ^ 2 ≠ 1) :
    LinearMap.trace ℂ (V F) (Tm ∘ₗ R !![a, 0; 0, a⁻¹]) = 0 := by
  rw [tr_T]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, inv_eq_zero, ha, if_false,
    Finset.sum_const_zero]
  have hc : a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ha2
  have h2 : ∀ s : F, (∑ y : F, if (s * y - 1) * a = s * (y * a⁻¹)
      then chi F (y * a⁻¹) else 0) = chi F s * chi F (a * (a ^ 2 - 1)) := by
    intro s
    by_cases hs : s = 0
    · subst hs; simp [ha, chi_zero]
    rw [Finset.sum_eq_single (a ^ 2 / (s * (a ^ 2 - 1)))]
    · rw [if_pos (by field_simp; ring), ← chi_mul]
      exact chi_eq (inv_ne_zero (mul_ne_zero hs hc)) (by field_simp)
    · intro y _ hy
      rw [if_neg]
      intro h
      apply hy
      field_simp at h ⊢
      linear_combination h
    · simp
  simp only [h2, ← Finset.sum_mul, chi_sum hF, zero_mul]

lemma dimV : Module.finrank ℂ (V F) = Fintype.card F + 1 := by
  rw [(E (F := F)).finrank_eq]; simp

lemma tr0 : LinearMap.trace ℂ (V F) Tm = 0 := by
  have h := tr_u (F := F) 0
  have : R (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) F) = LinearMap.id := by
    ext φ v
    rw [R_apply]
    simp [act]
  rw [this, LinearMap.comp_id] at h
  simpa [chi_zero] using h

lemma eig_dim {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (T : W →ₗ[ℂ] W)
    (l : ℂ) (hl : l ≠ 0) (h2 : ∀ x, T (T x) = (l ^ 2) • x) (h0 : LinearMap.trace ℂ W T = 0) :
    2 * Module.finrank ℂ (Module.End.eigenspace T l) = Module.finrank ℂ W := by
  have hp : LinearMap.IsProj (Module.End.eigenspace T l)
      ((2 : ℂ)⁻¹ • (LinearMap.id + l⁻¹ • T)) := by
    constructor
    · intro x
      rw [Module.End.mem_eigenspace_iff]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add, h2]
      match_scalars <;> field_simp
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hx]
      match_scalars
      field_simp
      norm_num
  have := hp.trace
  rw [map_smul, map_add, map_smul, h0, LinearMap.trace_id] at this
  simp only [smul_eq_mul, mul_zero, add_zero] at this
  have h3 : (2 : ℂ) * (Module.finrank ℂ (Module.End.eigenspace T l) : ℂ) = Module.finrank ℂ W := by
    rw [← this]; ring
  exact_mod_cast h3

lemma eig_compl {W : Type*} [AddCommGroup W] [Module ℂ W] (T : W →ₗ[ℂ] W)
    (l : ℂ) (hl : l ≠ 0) (h2 : ∀ x, T (T x) = (l ^ 2) • x) :
    IsCompl (Module.End.eigenspace T l) (Module.End.eigenspace T (-l)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h3
    rw [Module.End.mem_eigenspace_iff] at h1 h3
    have h4 : (2 * l) • x = 0 := by
      have h5 : l • x - (-l) • x = 0 := by rw [← h1, ← h3, sub_self]
      rw [← h5]
      module
    exact (smul_eq_zero.mp h4).resolve_left (mul_ne_zero two_ne_zero hl)
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    rw [Submodule.mem_sup]
    refine ⟨(2 : ℂ)⁻¹ • (x + l⁻¹ • T x), ?_, (2 : ℂ)⁻¹ • (x - l⁻¹ • T x), ?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      simp only [map_smul, map_add, h2]
      match_scalars <;> field_simp
    · rw [Module.End.mem_eigenspace_iff]
      simp only [map_smul, map_sub, h2]
      match_scalars <;> field_simp
    · match_scalars <;> norm_num

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_304899.main := by
  intro F _ _ _ hF
  haveI : FiniteDimensional ℂ (OMA.S_mo_304899.V F) :=
    Module.Finite.equiv (OMA_Helpers.E (F := F)).symm
  have hq : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : OMA.S_mo_304899.chi F (-1) * OMA.S_mo_304899.chi F (-1) = 1 :=
    OMA_Helpers.chi_sq (neg_ne_zero.mpr one_ne_zero)
  refine ⟨OMA_Helpers.Tm, OMA_Helpers.R, fun _ _ => rfl, fun _ _ _ _ => rfl,
    OMA_Helpers.Tm_comm, ?_, OMA_Helpers.dimV, OMA_Helpers.tr0, OMA_Helpers.tr_u,
    OMA_Helpers.tr_d hF, ?_⟩
  · ext φ v
    exact OMA_Helpers.Tm_sq hF φ v
  intro l hl
  have hl0 : l ≠ 0 := by
    rintro rfl
    have h : OMA.S_mo_304899.chi F (-1) * (Fintype.card F : ℂ) = 0 := by rw [← hl]; simp
    rcases mul_eq_zero.mp h with h | h
    · rw [h] at hm; simp at hm
    · exact hq h
  have h2 : ∀ x : OMA.S_mo_304899.V F, OMA_Helpers.Tm (OMA_Helpers.Tm x) = (l ^ 2) • x := by
    intro x
    ext v
    rw [hl]
    exact OMA_Helpers.Tm_sq hF x v
  have hc : ∀ (g : Matrix (Fin 2) (Fin 2) F), g.det = 1 → ∀ (m : ℂ),
      ∀ φ ∈ Module.End.eigenspace (OMA_Helpers.Tm (F := F)) m,
        OMA_Helpers.R g φ ∈ Module.End.eigenspace (OMA_Helpers.Tm (F := F)) m := by
    intro g hg m φ hφ
    rw [Module.End.mem_eigenspace_iff] at hφ ⊢
    have := LinearMap.congr_fun (OMA_Helpers.Tm_comm g hg) φ
    simp only [LinearMap.comp_apply] at this
    rw [this, hφ, map_smul]
  refine ⟨hl0, OMA_Helpers.eig_compl _ l hl0 h2, fun g hg => ⟨hc g hg l, hc g hg (-l)⟩,
    ?_, ?_, ?_⟩
  · rw [OMA_Helpers.eig_dim _ l hl0 h2 OMA_Helpers.tr0, OMA_Helpers.dimV]
  · rw [OMA_Helpers.eig_dim _ (-l) (neg_ne_zero.mpr hl0) (by simpa using h2) OMA_Helpers.tr0,
      OMA_Helpers.dimV]
  · intro b
    rw [OMA_Helpers.tr_u, div_eq_iff hl0, neg_eq_neg_one_mul b, OMA_Helpers.chi_mul]
    linear_combination -(OMA.S_mo_304899.chi F b) * hl
