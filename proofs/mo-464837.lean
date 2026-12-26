import OMAStatements.S_mo_464837
import Mathlib

open OMA.S_mo_464837

namespace OMAMo464837Proof

/-! ### 1. Bruhat decompositions of `GL_2(F)` and `SL_2(F)` -/

private lemma gl_det_val {F : Type} [Field F] (g : GL2 F) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = (g.det : F) := by
  have := Matrix.det_fin_two g.val
  simpa [Matrix.GeneralLinearGroup.val_det_apply] using this.symm

private lemma sl_det_val {F : Type} [Field F] (g : SL2 F) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  have := Matrix.det_fin_two g.val
  have h1 : g.val.det = 1 := g.prop
  exact this.symm.trans h1

private lemma gl_bruhat {F : Type} [Field F] (g : GL2 F) :
    IsUpperGL g ∨ ∃ (b : GL2 F) (x : F), IsUpperGL b ∧ g = b * weylGL F * unipGL x := by
  by_cases hc : g.val 1 0 = 0
  · exact Or.inl hc
  · right
    set a := g.val 0 0; set b₀ := g.val 0 1; set c := g.val 1 0; set d := g.val 1 1
    set x := d / c
    have hd : a * d - b₀ * c = (g.det : F) := gl_det_val g
    have hdet_b : (!![(g.det : F) / c, a; 0, c] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, sub_zero]
      exact mul_ne_zero (div_ne_zero g.det.ne_zero hc) hc
    let bm : GL2 F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(g.det : F) / c, a; 0, c] hdet_b
    refine ⟨bm, x, by simp [bm, Matrix.GeneralLinearGroup.mkOfDetNeZero, IsUpperGL], ?_⟩
    apply Units.ext; ext i j
    change g.val i j = ((bm.val * (weylSL F).val) * (unipSL x).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [bm, weylSL, unipSL, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply,
        Fin.sum_univ_two, a, c, d, x]
    · have hgd : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := Matrix.det_fin_two g.val
      have hc' : g.val 1 0 ≠ 0 := hc
      rw [hgd]; field_simp [hc']; ring
    · exact (mul_div_cancel₀ d hc).symm

private lemma sl_bruhat {F : Type} [Field F] (g : SL2 F) :
    IsUpperSL g ∨ ∃ (b : SL2 F) (x : F), IsUpperSL b ∧ g = b * weylSL F * unipSL x := by
  by_cases hc : g.val 1 0 = 0
  · exact Or.inl hc
  · right
    set a := g.val 0 0; set b₀ := g.val 0 1; set c := g.val 1 0; set d := g.val 1 1
    set x := d / c
    have hd : a * d - b₀ * c = 1 := sl_det_val g
    have hdet_b : (!![c⁻¹, a; 0, c] : Matrix (Fin 2) (Fin 2) F).det = 1 := by
      rw [Matrix.det_fin_two]; simp [hc]
    let bm : SL2 F := ⟨!![c⁻¹, a; 0, c], hdet_b⟩
    refine ⟨bm, x, rfl, ?_⟩
    ext i j
    change g.val i j = ((bm.val * (weylSL F).val) * (unipSL x).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [bm, weylSL, unipSL, Matrix.mul_apply, Fin.sum_univ_two, a, c, d, x]
    · have h1 := sl_det_val g
      have hc' : g.val 1 0 ≠ 0 := hc
      field_simp [hc']; linear_combination -h1
    · exact (mul_div_cancel₀ d hc).symm

/-! ### 2. Upper-triangular helpers and restriction isomorphism -/

private lemma upper_sl_diag1 {F : Type} [Field F] (b : SL2 F) (hb : IsUpperSL b) :
    glDiag1 (Matrix.SpecialLinearGroup.toGL b) hb = (slDiag0 b hb)⁻¹ := by
  apply Units.ext
  have hd : b.val 0 0 * b.val 1 1 = 1 := by
    have := sl_det_val b; rw [hb, mul_zero, sub_zero] at this; exact this
  exact eq_inv_of_mul_eq_one_right hd

private lemma upper_mul_closed {F : Type} [Field F] (b₁ b₂ : GL2 F)
    (h₁ : IsUpperGL b₁) (h₂ : IsUpperGL b₂) : IsUpperGL (b₁ * b₂) := by
  change (b₁.val * b₂.val) 1 0 = 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [show b₁.val 1 0 = 0 from h₁, show b₂.val 1 0 = 0 from h₂]; ring

private lemma upper_mul_diag0 {F : Type} [Field F] (b₁ b₂ : GL2 F)
    (h₁ : IsUpperGL b₁) (h₂ : IsUpperGL b₂) (h12 : IsUpperGL (b₁ * b₂)) :
    glDiag0 (b₁ * b₂) h12 = glDiag0 b₁ h₁ * glDiag0 b₂ h₂ := by
  apply Units.ext
  change (b₁.val * b₂.val) 0 0 = b₁.val 0 0 * b₂.val 0 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [show b₂.val 1 0 = 0 from h₂]; ring

private lemma upper_inv_closed {F : Type} [Field F] (b : GL2 F) (hb : IsUpperGL b) :
    IsUpperGL b⁻¹ := by
  have hm : (b⁻¹.val * b.val) 1 0 = 0 := by
    have : b⁻¹.val * b.val = 1 := by change (b⁻¹ * b).val = 1; simp
    rw [this]; simp
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hm
  rw [hb, mul_zero, add_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right (glDiag0 b hb).ne_zero

private lemma upper_inv_diag0 {F : Type} [Field F] (b : GL2 F) (hb : IsUpperGL b) :
    glDiag0 b⁻¹ (upper_inv_closed b hb) = (glDiag0 b hb)⁻¹ := by
  have hm := upper_mul_diag0 b⁻¹ b (upper_inv_closed b hb) hb (by simp [IsUpperGL])
  have h1 : glDiag0 (b⁻¹ * b) (by simp [IsUpperGL]) = 1 := Units.ext (by simp [glDiag0])
  exact eq_inv_of_mul_eq_one_left (hm.symm.trans h1)

private lemma res_equiv {F : Type} [Field F] (χ₁ χ₂ : Fˣ →* ℂˣ) :
    ∃ e : IndGL χ₁ χ₂ ≃ₗ[ℂ] IndSL (χ₁ * χ₂⁻¹),
      (∀ (f : IndGL χ₁ χ₂) (g : SL2 F), (e f).val g = f.val (Matrix.SpecialLinearGroup.toGL g)) ∧
      (∀ (f : IndGL χ₁ χ₂) (h g : SL2 F),
        (e ⟨rActGL (Matrix.SpecialLinearGroup.toGL h) f.val, fun b g' hb => by
          change f.val (b * g' * _) = _; rw [mul_assoc]; exact f.prop b _ hb⟩).val g =
        (e f).val (g * h)) := by
  let diagGL (d : Fˣ) : GL2 F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : F), 0; 0, 1] (by
      rw [Matrix.det_fin_two]; simp [d.ne_zero])
  have hdiag_up (d : Fˣ) : IsUpperGL (diagGL d) := by
    simp [diagGL, Matrix.GeneralLinearGroup.mkOfDetNeZero, IsUpperGL]
  have hdiag0 (d : Fˣ) : glDiag0 (diagGL d) (hdiag_up d) = d :=
    Units.ext (by simp [glDiag0, diagGL, Matrix.GeneralLinearGroup.mkOfDetNeZero])
  have hdiag1 (d : Fˣ) : glDiag1 (diagGL d) (hdiag_up d) = 1 :=
    Units.ext (by simp [glDiag1, diagGL, Matrix.GeneralLinearGroup.mkOfDetNeZero])
  have hdiag_det (d : Fˣ) : (diagGL d).val.det = (d : F) := by
    simp [diagGL, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
  have hdiag_inv_det (d : Fˣ) : (diagGL d)⁻¹.val.det = (d : F)⁻¹ := by
    have hm : (diagGL d)⁻¹.val * (diagGL d).val = 1 := by
      change ((diagGL d)⁻¹ * diagGL d).val = 1; simp
    have hdm := congr_arg Matrix.det hm
    rw [Matrix.det_mul, Matrix.det_one, hdiag_det] at hdm
    exact eq_inv_of_mul_eq_one_left hdm
  let mkSL (g : GL2 F) : SL2 F :=
    ⟨(diagGL g.det)⁻¹.val * g.val, by
      rw [Matrix.det_mul, hdiag_inv_det]
      have hgd : g.val.det = (g.det : F) := by simp [Matrix.GeneralLinearGroup.val_det_apply]
      rw [hgd, inv_mul_cancel₀ g.det.ne_zero]⟩
  have hmkSL_eq (g : GL2 F) : g = diagGL g.det * Matrix.SpecialLinearGroup.toGL (mkSL g) := by
    apply Units.ext
    change g.val = (diagGL g.det).val * ((diagGL g.det)⁻¹.val * g.val)
    rw [← Matrix.mul_assoc, show (diagGL g.det).val * (diagGL g.det)⁻¹.val = 1 by
      change (diagGL g.det * (diagGL g.det)⁻¹).val = 1; simp, Matrix.one_mul]
  let toFun : IndGL χ₁ χ₂ →ₗ[ℂ] IndSL (χ₁ * χ₂⁻¹) :=
    { toFun := fun f => ⟨fun s => f.val (Matrix.SpecialLinearGroup.toGL s), by
        intro b s hb
        have h := f.prop (Matrix.SpecialLinearGroup.toGL b) (Matrix.SpecialLinearGroup.toGL s) hb
        have h0 : glDiag0 (Matrix.SpecialLinearGroup.toGL b) hb = slDiag0 b hb := rfl
        have h1 : glDiag1 (Matrix.SpecialLinearGroup.toGL b) hb = (slDiag0 b hb)⁻¹ :=
          upper_sl_diag1 b hb
        rw [h0, h1] at h
        dsimp only
        rw [map_mul, h]
        simp [MonoidHom.mul_apply, map_inv]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invFun : IndSL (χ₁ * χ₂⁻¹) → IndGL χ₁ χ₂ := fun h =>
    ⟨fun g => (χ₁ g.det : ℂ) * h.val (mkSL g), by
      intro b g hb
      have hdet_bg : (b * g).det = b.det * g.det := map_mul _ _ _
      let tGL : GL2 F := (diagGL (b * g).det)⁻¹ * b * diagGL g.det
      have ht_det : tGL.val.det = 1 := by
        change ((diagGL (b * g).det)⁻¹.val * b.val * (diagGL g.det).val).det = 1
        rw [Matrix.det_mul, Matrix.det_mul, hdiag_inv_det, hdiag_det,
          show b.val.det = (b.det : F) by simp [Matrix.GeneralLinearGroup.val_det_apply],
          hdet_bg, Units.val_mul, mul_inv_rev]
        have hb0 : (b.det : F) ≠ 0 := b.det.ne_zero
        have hg0 : (g.det : F) ≠ 0 := g.det.ne_zero
        field_simp [hb0, hg0]
      let t : SL2 F := ⟨tGL.val, ht_det⟩
      have hmk_mul : mkSL (b * g) = t * mkSL g := by
        ext i j
        have h2 : g.val = (diagGL g.det).val * (mkSL g).val :=
          congr_arg (fun u : GL2 F => u.val) (hmkSL_eq g)
        change ((diagGL (b * g).det)⁻¹.val * (b.val * g.val)) i j =
          (((diagGL (b * g).det)⁻¹.val * b.val * (diagGL g.det).val) * (mkSL g).val) i j
        congr 1
        conv_lhs => rw [h2]
        simp only [Matrix.mul_assoc]
      have ht_upGL : IsUpperGL tGL :=
        upper_mul_closed _ _ (upper_mul_closed _ _ (upper_inv_closed _ (hdiag_up _)) hb) (hdiag_up _)
      have ht_up : IsUpperSL t := ht_upGL
      have ht_diag0 : slDiag0 t ht_up = b.det⁻¹ * glDiag0 b hb := by
        have h12 := upper_mul_closed _ _ (upper_inv_closed _ (hdiag_up (b * g).det)) hb
        have h1 := upper_mul_diag0 _ _ (upper_inv_closed _ (hdiag_up (b * g).det)) hb h12
        have h2 := upper_mul_diag0 _ _ h12 (hdiag_up g.det) ht_upGL
        have heq : glDiag0 tGL ht_upGL = b.det⁻¹ * glDiag0 b hb := by
          rw [h2, h1, upper_inv_diag0 _ (hdiag_up (b * g).det), hdiag0, hdiag0, hdet_bg, mul_inv_rev]
          simp [mul_left_comm, mul_comm]
        exact Units.ext (congr_arg Units.val heq)
      have hdet_eq : b.det = glDiag0 b hb * glDiag1 b hb := by
        apply Units.ext
        have hdb := Matrix.det_fin_two b.val
        rw [show b.val 1 0 = 0 from hb, mul_zero, sub_zero] at hdb
        simpa [Matrix.GeneralLinearGroup.val_det_apply, glDiag0, glDiag1] using hdb
      dsimp only
      rw [hmk_mul, h.prop t (mkSL g) ht_up, ht_diag0, hdet_bg, hdet_eq]
      have hd_inv : (glDiag0 b hb * glDiag1 b hb)⁻¹ * glDiag0 b hb = (glDiag1 b hb)⁻¹ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [hd_inv]
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv,
        Units.val_mul, Units.val_inv_eq_inv_val]
      have hne1 : (χ₁ (glDiag0 b hb) : ℂ) ≠ 0 := (χ₁ _).ne_zero
      have hne2 : (χ₁ (glDiag1 b hb) : ℂ) ≠ 0 := (χ₁ _).ne_zero
      have hne3 : (χ₂ (glDiag1 b hb) : ℂ) ≠ 0 := (χ₂ _).ne_zero
      have hne4 : (χ₁ g.det : ℂ) ≠ 0 := (χ₁ _).ne_zero
      field_simp [hne1, hne2, hne3, hne4]⟩
  refine ⟨LinearEquiv.ofLinearMap toFun
    { toFun := invFun
      map_add' := fun h₁ h₂ => by
        ext g
        change (χ₁ g.det : ℂ) * (h₁.val (mkSL g) + h₂.val (mkSL g)) =
          (χ₁ g.det : ℂ) * h₁.val (mkSL g) + (χ₁ g.det : ℂ) * h₂.val (mkSL g)
        ring
      map_smul' := fun c h => by ext g; change _ * (c * h.val _) = c * (_ * h.val _); ring }
    ?_ ?_, fun _ _ => rfl,
    fun f g s => by
      change f.val (Matrix.SpecialLinearGroup.toGL s * Matrix.SpecialLinearGroup.toGL g) =
        f.val (Matrix.SpecialLinearGroup.toGL (s * g))
      rw [map_mul]⟩
  · ext h s
    change (χ₁ (Matrix.SpecialLinearGroup.toGL s).det : ℂ) *
      h.val (mkSL (Matrix.SpecialLinearGroup.toGL s)) = h.val s
    have hdet1 : (Matrix.SpecialLinearGroup.toGL s).det = 1 :=
      Units.ext (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using s.prop)
    have hmkeq : mkSL (Matrix.SpecialLinearGroup.toGL s) = s := by
      ext i j
      change ((diagGL (Matrix.SpecialLinearGroup.toGL s).det)⁻¹.val * s.val) i j = s.val i j
      rw [hdet1]
      have hd1 : diagGL (1 : Fˣ) = 1 := by
        apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;>
          simp [diagGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
      rw [hd1, inv_one]; exact congr_fun (congr_fun (Matrix.one_mul s.val) i) j
    rw [hdet1, hmkeq, map_one, Units.val_one, one_mul]
  · ext f g
    change (χ₁ g.det : ℂ) * f.val (Matrix.SpecialLinearGroup.toGL (mkSL g)) = f.val g
    have hf := f.prop (diagGL g.det) (Matrix.SpecialLinearGroup.toGL (mkSL g)) (hdiag_up g.det)
    rw [← hmkSL_eq g, hdiag0, hdiag1, map_one, Units.val_one, mul_one] at hf
    exact hf.symm

/-! ### 3. Clifford / Labesse-Langlands eigenspace splitting lemma -/

private lemma clifford_split {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : GL2 F →* (V →ₗ[ℂ] V)) (χ : Fˣ →* ℂˣ) (A : V →ₗ[ℂ] V)
    (hχ2 : χ ^ 2 = 1) (hχne : χ ≠ 1)
    (hA2 : A.comp A = LinearMap.id) (hAp : A ≠ LinearMap.id) (hAm : A ≠ -LinearMap.id)
    (hcomm : ∀ (g : GL2 F) (v : V), A (ρ g v) = (χ g.det : ℂ) • ρ g (A v)) :
    ∃ (Vp Vm : Submodule ℂ V),
      Vp ≠ ⊥ ∧ Vm ≠ ⊥ ∧ Vp ≠ ⊤ ∧ Vm ≠ ⊤ ∧ Vp ⊓ Vm = ⊥ ∧ Vp ⊔ Vm = ⊤ ∧
      (∀ g : SL2 F, ∀ v ∈ Vp, ρ (Matrix.SpecialLinearGroup.toGL g) v ∈ Vp) ∧
      (∀ g : SL2 F, ∀ v ∈ Vm, ρ (Matrix.SpecialLinearGroup.toGL g) v ∈ Vm) ∧
      (∃ g₀ : GL2 F, (χ g₀.det : ℂ) = -1 ∧
        (∀ v ∈ Vp, ρ g₀ v ∈ Vm) ∧ (∀ v ∈ Vm, ρ g₀ v ∈ Vp)) := by
  let Vp : Submodule ℂ V := LinearMap.ker (A - LinearMap.id)
  let Vm : Submodule ℂ V := LinearMap.ker (A + LinearMap.id)
  have hmem_p (v : V) : v ∈ Vp ↔ A v = v := by simp [Vp, LinearMap.mem_ker, sub_eq_zero]
  have hmem_m (v : V) : v ∈ Vm ↔ A v = -v := by simp [Vm, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hA_apply (v : V) : A (A v) = v := by simpa using LinearMap.congr_fun hA2 v
  have hVp_ne : Vp ≠ ⊥ := by
    intro hb; apply hAm; ext v
    have hmem : v + A v ∈ Vp := (hmem_p _).mpr (by rw [map_add, hA_apply, add_comm])
    have h0 : v + A v = 0 := (Submodule.mem_bot ℂ).mp (hb ▸ hmem)
    exact eq_neg_of_add_eq_zero_right h0
  have hVm_ne : Vm ≠ ⊥ := by
    intro hb; apply hAp; ext v
    have hmem : v - A v ∈ Vm := (hmem_m _).mpr (by rw [map_sub, hA_apply]; abel)
    have h0 : v - A v = 0 := (Submodule.mem_bot ℂ).mp (hb ▸ hmem)
    exact (sub_eq_zero.mp h0).symm
  have hinf : Vp ⊓ Vm = ⊥ := by
    refine eq_bot_iff.mpr fun v ⟨hp, hm⟩ => ?_
    have hp' := (hmem_p v).mp hp; have hm' := (hmem_m v).mp hm
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul, show v + v = A v + v by rw [hp'], hm', neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsup : Vp ⊔ Vm = ⊤ := by
    rw [Submodule.eq_top_iff']; intro v
    have hp : (2 : ℂ)⁻¹ • (v + A v) ∈ Vp := by rw [hmem_p, map_smul, map_add, hA_apply, add_comm]
    have hm : (2 : ℂ)⁻¹ • (v - A v) ∈ Vm := by
      rw [hmem_m, map_smul, map_sub, hA_apply, ← smul_neg]; congr 1; abel
    have hsum : (2 : ℂ)⁻¹ • (v + A v) + (2 : ℂ)⁻¹ • (v - A v) = v := by
      rw [← smul_add, show v + A v + (v - A v) = v + v by abel, ← two_smul ℂ v, smul_smul]; norm_num
    rw [← hsum]; exact Submodule.add_mem_sup hp hm
  have hVp_top : Vp ≠ ⊤ := fun ht => hVm_ne (by rwa [ht, top_inf_eq] at hinf)
  have hVm_top : Vm ≠ ⊤ := fun ht => hVp_ne (by rwa [ht, inf_top_eq] at hinf)
  have hdet_sl (g : SL2 F) : (Matrix.SpecialLinearGroup.toGL g).det = 1 :=
    Units.ext (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using g.prop)
  have hSL_p : ∀ g : SL2 F, ∀ v ∈ Vp, ρ (Matrix.SpecialLinearGroup.toGL g) v ∈ Vp := fun g v hv => by
    rw [hmem_p] at hv ⊢; rw [hcomm, hv, hdet_sl, map_one, Units.val_one, one_smul]
  have hSL_m : ∀ g : SL2 F, ∀ v ∈ Vm, ρ (Matrix.SpecialLinearGroup.toGL g) v ∈ Vm := fun g v hv => by
    rw [hmem_m] at hv ⊢; rw [hcomm, hv, hdet_sl, map_one, Units.val_one, one_smul, map_neg]
  have hex : ∃ d : Fˣ, (χ d : ℂ) = -1 := by
    by_contra hall; push Not at hall; apply hχne; ext d
    have hsq : (χ d : ℂ) ^ 2 = 1 := by
      simpa [MonoidHom.pow_apply, pow_two] using congr_arg (fun φ : Fˣ →* ℂˣ => (φ d : ℂ)) hχ2
    exact (sq_eq_one_iff.mp hsq).resolve_right (hall d)
  obtain ⟨d, hd⟩ := hex
  let g₀ : GL2 F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : F), 0; 0, 1] (by
    rw [Matrix.det_fin_two]; simp [d.ne_zero])
  have hg₀_det : g₀.det = d :=
    Units.ext (by simp [g₀, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two])
  refine ⟨Vp, Vm, hVp_ne, hVm_ne, hVp_top, hVm_top, hinf, hsup, hSL_p, hSL_m, g₀,
    by rw [hg₀_det, hd],
    fun v hv => by rw [hmem_p] at hv; rw [hmem_m, hcomm, hg₀_det, hd, hv, neg_one_smul],
    fun v hv => by rw [hmem_m] at hv; rw [hmem_p, hcomm, hg₀_det, hd, hv, map_neg, neg_one_smul, neg_neg]⟩

/-! ### 4. Quadratic characters of `ℚ_pˣ` for odd prime `p` -/

private lemma padic_norm_eq_one_iff_not_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ‖x‖ = 1 ↔ ¬ (↑p : ℤ_[p]) ∣ x := by
  constructor
  · intro h hd; exact not_lt_of_ge h.ge ((PadicInt.norm_lt_one_iff_dvd x).mpr hd)
  · intro hnd; exact le_antisymm (PadicInt.norm_le_one x)
      (not_lt.mp (mt (PadicInt.norm_lt_one_iff_dvd x).mp hnd))

private lemma padic_toZMod_surj {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    ∃ a : ℤ_[p], PadicInt.toZMod a = r :=
  ⟨(r.val : ℤ_[p]), by simp⟩

private lemma padic_toZMod_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (↑p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private lemma padic_isSquare_of_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (u : ℤ_[p]) (hu : ‖u‖ = 1) (hsq : IsSquare (PadicInt.toZMod u)) : IsSquare u := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨a, ha⟩ := padic_toZMod_surj (p := p) r
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C u
  have hFa : ‖F.aeval a‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← padic_toZMod_eq_zero_iff]
    simp [F, ha, ← hr, sq]
  have hderiv : F.derivative.aeval a = 2 * a := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow]
  have h2_norm : ‖(2 : ℤ_[p])‖ = 1 := by
    rw [padic_norm_eq_one_iff_not_dvd, ← padic_toZMod_eq_zero_iff,
      show (2 : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) by norm_num, map_natCast, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)
  have ha_norm : ‖a‖ = 1 := by
    rw [padic_norm_eq_one_iff_not_dvd, ← padic_toZMod_eq_zero_iff]
    intro h0
    have hu0 : PadicInt.toZMod u = 0 := by rw [hr, ← ha, h0, mul_zero]
    have hlt := (PadicInt.norm_lt_one_iff_dvd u).mpr ((padic_toZMod_eq_zero_iff u).mp hu0)
    linarith
  have hnorm_lt : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hderiv, norm_mul, h2_norm, ha_norm]; simpa using hFa
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hnorm_lt
  exact ⟨z, by simp [F, sub_eq_zero, sq] at hz; exact hz.symm⟩

private lemma padic_unit_sq_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (u : ℤ_[p]ˣ) :
    IsSquare u ↔ IsSquare (Units.map PadicInt.toZMod.toMonoidHom u) := by
  constructor
  · rintro ⟨v, hv⟩; exact ⟨Units.map PadicInt.toZMod.toMonoidHom v, by rw [← map_mul, ← hv]⟩
  · rintro ⟨r, hr⟩
    have hsq : IsSquare (PadicInt.toZMod (u : ℤ_[p])) :=
      ⟨(r : ZMod p), by simpa using congr_arg Units.val hr⟩
    have hu_norm : ‖(u : ℤ_[p])‖ = 1 := by
      rw [padic_norm_eq_one_iff_not_dvd, ← padic_toZMod_eq_zero_iff]
      exact (Units.map PadicInt.toZMod.toMonoidHom u).ne_zero
    obtain ⟨z, hz⟩ := padic_isSquare_of_zmod hp2 u hu_norm hsq
    have hz_unit : IsUnit z := by
      by_contra hnu
      have hlt : ‖z‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one z)
        fun h1 => hnu (PadicInt.isUnit_iff.mpr h1)
      have hult : ‖(u : ℤ_[p])‖ < 1 := by rw [hz, norm_mul]; nlinarith [norm_nonneg z]
      linarith
    obtain ⟨v, hv⟩ := hz_unit
    exact ⟨v, Units.ext (by simpa [hv] using hz)⟩

private lemma padic_mod_squares_card {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (ℚ_[p]ˣ ⧸ (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range) = 4 ∧
    Nat.card {χ : ℚ_[p]ˣ →* ℂˣ // χ ^ 2 = 1 ∧ χ ≠ 1} = 3 := by
  have hp_prime : Nat.Prime p := Fact.out
  haveI : NeZero p := ⟨hp_prime.ne_zero⟩
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
  set m : ℕ := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  have hne_neg1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by rw [← neg_eq_iff_add_eq_zero, ← h]
      rw [show ((2 : ℕ) : ZMod p) = 1 + 1 by norm_num]; exact this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  have hpow_pm (r : (ZMod p)ˣ) : (r : ZMod p) ^ m = 1 ∨ (r : ZMod p) ^ m = -1 := by
    have hsq : ((r : ZMod p) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2m]; exact ZMod.pow_card_sub_one_eq_one r.ne_zero
    exact sq_eq_one_iff.mp hsq
  let qChar : (ZMod p)ˣ →* Multiplicative (ZMod 2) :=
    { toFun := fun r => if (r : ZMod p) ^ m = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
      map_one' := by simp
      map_mul' := fun a b => by
        rcases hpow_pm a with ha | ha <;> rcases hpow_pm b with hb | hb
        · simp [mul_pow, ha, hb]
        · have hab : ((a * b : (ZMod p)ˣ) : ZMod p) ^ m ≠ 1 := by
            rw [Units.val_mul, mul_pow, ha, hb, one_mul]; exact hne_neg1.symm
          have hbn : (b : ZMod p) ^ m ≠ 1 := by rw [hb]; exact hne_neg1.symm
          rw [if_pos ha, if_neg hbn, if_neg hab]; simp
        · have hab : ((a * b : (ZMod p)ˣ) : ZMod p) ^ m ≠ 1 := by
            rw [Units.val_mul, mul_pow, ha, hb, mul_one]; exact hne_neg1.symm
          have han : (a : ZMod p) ^ m ≠ 1 := by rw [ha]; exact hne_neg1.symm
          rw [if_neg han, if_pos hb, if_neg hab]; simp
        · have hab : ((a * b : (ZMod p)ˣ) : ZMod p) ^ m = 1 := by
            rw [Units.val_mul, mul_pow, ha, hb]; ring
          have han : (a : ZMod p) ^ m ≠ 1 := by rw [ha]; exact hne_neg1.symm
          have hbn : (b : ZMod p) ^ m ≠ 1 := by rw [hb]; exact hne_neg1.symm
          rw [if_neg han, if_neg hbn, if_pos hab]
          exact (by decide : Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) }
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
    simpa [hcard] using orderOf_eq_card_of_forall_mem_zpowers hg
  have hq_nr : qChar g = Multiplicative.ofAdd 1 := by
    change (if (g : ZMod p) ^ m = 1 then _ else _) = _
    rw [if_neg]; intro h1
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1))
    rw [hord] at hdvd
    have hm_pos : 0 < m := by
      have : 2 < p := lt_of_le_of_ne hp_prime.two_le hp2.symm; omega
    have := Nat.le_of_dvd hm_pos hdvd; omega
  have hq_ker (r : (ZMod p)ˣ) : qChar r = 1 ↔ IsSquare r := by
    constructor
    · intro h1
      have hr : (r : ZMod p) ^ m = 1 := by
        change (if (r : ZMod p) ^ m = 1 then Multiplicative.ofAdd (0 : ZMod 2)
          else Multiplicative.ofAdd 1) = Multiplicative.ofAdd 0 at h1
        by_contra hne; rw [if_neg hne] at h1
        exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg r)
      have hgm : g ^ (k * (m : ℤ)) = 1 := by
        rw [zpow_mul, hk, zpow_natCast]; exact Units.ext (by simpa using hr)
      have hdvd : (p - 1 : ℤ) ∣ k * (m : ℤ) := by
        have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hgm
        rw [hord] at h1
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
          have := hp_prime.pos; omega
        rwa [hp1] at h1
      have hm_pos : (0 : ℤ) < (m : ℤ) := by
        have : 2 < p := lt_of_le_of_ne hp_prime.two_le hp2.symm; omega
      have h2k : (2 : ℤ) ∣ k := by
        rw [show (p - 1 : ℤ) = 2 * (m : ℤ) by omega] at hdvd
        exact (mul_dvd_mul_iff_right (ne_of_gt hm_pos)).mp hdvd
      obtain ⟨j, hj⟩ := h2k
      exact ⟨g ^ j, by rw [← hk, hj, two_mul, zpow_add]⟩
    · rintro ⟨s, hs⟩
      change (if (r : ZMod p) ^ m = 1 then Multiplicative.ofAdd (0 : ZMod 2)
        else Multiplicative.ofAdd 1) = Multiplicative.ofAdd 0
      rw [if_pos]
      rw [hs, Units.val_mul, ← sq, ← pow_mul, h2m]
      exact ZMod.pow_card_sub_one_eq_one s.ne_zero
  obtain ⟨u₀, hu₀⟩ := padic_toZMod_surj (p := p) (g : ZMod p)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [padic_norm_eq_one_iff_not_dvd, ← padic_toZMod_eq_zero_iff, hu₀]; exact g.ne_zero
  let uZ : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr hu₀_norm).unit
  have huZ_map : Units.map PadicInt.toZMod.toMonoidHom uZ = g := Units.ext hu₀
  let uQ : ℚ_[p]ˣ := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom uZ
  let pQ : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  have hwPart_norm (x : ℚ_[p]ˣ) : ‖(x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation)‖ = 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    rw [norm_mul, norm_zpow, Padic.norm_eq_zpow_neg_valuation x.ne_zero, Padic.norm_p, inv_zpow,
      ← zpow_neg, neg_neg, ← zpow_add₀ (ne_of_gt hp_pos), neg_add_cancel, zpow_zero]
  let wPartZ (x : ℚ_[p]ˣ) : ℤ_[p] :=
    ⟨(x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation), by rw [hwPart_norm x]⟩
  have hwPartZ_norm (x : ℚ_[p]ˣ) : ‖wPartZ x‖ = 1 := by
    change ‖((wPartZ x : ℤ_[p]) : ℚ_[p])‖ = 1; exact hwPart_norm x
  let wPart (x : ℚ_[p]ˣ) : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr (hwPartZ_norm x)).unit
  have hwPart_coe (x : ℚ_[p]ˣ) :
      ((wPart x : ℤ_[p]) : ℚ_[p]) = (x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation) := rfl
  have hwPart_mul (x y : ℚ_[p]ˣ) : wPart (x * y) = wPart x * wPart y := by
    apply Units.ext; apply Subtype.ext
    change ((wPart (x * y) : ℤ_[p]) : ℚ_[p]) = ((wPart x : ℤ_[p]) : ℚ_[p]) * ((wPart y : ℤ_[p]) : ℚ_[p])
    rw [hwPart_coe, hwPart_coe, hwPart_coe, Units.val_mul,
      Padic.valuation_mul x.ne_zero y.ne_zero, neg_add,
      zpow_add₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)]
    ring
  have hwPart_one : wPart 1 = 1 := by
    apply Units.ext; apply Subtype.ext
    change ((wPart 1 : ℤ_[p]) : ℚ_[p]) = 1; rw [hwPart_coe]; simp
  let Φ : ℚ_[p]ˣ →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (((x : ℚ_[p]).valuation : ZMod 2),
        (qChar (Units.map PadicInt.toZMod.toMonoidHom (wPart x))).toAdd)
      map_one' := by rw [hwPart_one]; simp
      map_mul' := fun x y => by
        rw [hwPart_mul, map_mul, map_mul, Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero]
        simp [← ofAdd_add, Prod.mk_add_mk] }
  have hpQ_val : (pQ : ℚ_[p]).valuation = 1 := Padic.valuation_p
  have hwPart_pQ : wPart pQ = 1 := by
    apply Units.ext; apply Subtype.ext
    change ((wPart pQ : ℤ_[p]) : ℚ_[p]) = 1
    rw [hwPart_coe, hpQ_val]; simp [pQ, Nat.cast_ne_zero.mpr hp_prime.ne_zero]
  have huQ_val : (uQ : ℚ_[p]).valuation = 0 := by
    have h1 : ‖(uQ : ℚ_[p])‖ = 1 := hu₀_norm
    rw [Padic.norm_eq_zpow_neg_valuation uQ.ne_zero] at h1
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have h2 : -(uQ : ℚ_[p]).valuation = 0 :=
      (zpow_eq_one_iff_right₀ (by linarith : (0 : ℝ) ≤ (p : ℝ)) (ne_of_gt hp_gt)).mp h1
    omega
  have hwPart_uQ : wPart uQ = uZ := by
    apply Units.ext; apply Subtype.ext
    change ((wPart uQ : ℤ_[p]) : ℚ_[p]) = ((uZ : ℤ_[p]) : ℚ_[p])
    rw [hwPart_coe, huQ_val]; simp [uQ]
  have hΦ_p : Φ pQ = Multiplicative.ofAdd (1, 0) := by
    change Multiplicative.ofAdd _ = _; rw [hpQ_val, hwPart_pQ]; simp
  have hΦ_u : Φ uQ = Multiplicative.ofAdd (0, 1) := by
    change Multiplicative.ofAdd _ = _; rw [huQ_val, hwPart_uQ, huZ_map, hq_nr]; simp
  have hΦ_surj : Function.Surjective Φ := by
    intro y; rcases y with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact ⟨1, by rw [map_one]; rfl⟩
    · exact ⟨uQ, hΦ_u⟩
    · exact ⟨pQ, hΦ_p⟩
    · exact ⟨pQ * uQ, by rw [map_mul, hΦ_p, hΦ_u, ← ofAdd_add]; rfl⟩
  have hker : Φ.ker = (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range := by
    ext x; constructor
    · intro hx
      have hx' := Multiplicative.ofAdd.injective hx
      have hv0 : ((x : ℚ_[p]).valuation : ZMod 2) = 0 := congr_arg Prod.fst hx'
      have hq0 : qChar (Units.map PadicInt.toZMod.toMonoidHom (wPart x)) = 1 := by
        simpa using congr_arg Multiplicative.ofAdd (congr_arg Prod.snd hx')
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hv0
      obtain ⟨v, hv⟩ := (padic_unit_sq_iff hp2 (wPart x)).mpr ((hq_ker _).mp hq0)
      refine ⟨pQ ^ k * Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom v, ?_⟩
      change (pQ ^ k * Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom v) ^ 2 = x
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_zpow_eq_zpow_val]
      change ((p : ℚ_[p]) ^ k * ((v : ℤ_[p]) : ℚ_[p])) ^ 2 = (x : ℚ_[p])
      have hvQ : ((v : ℤ_[p]) : ℚ_[p]) ^ 2 = ((wPart x : ℤ_[p]) : ℚ_[p]) := by
        rw [sq, ← PadicInt.coe_mul, ← Units.val_mul, ← hv]
      rw [mul_pow, hvQ, hwPart_coe, hk]
      have hpk : ((p : ℚ_[p]) ^ k) ^ 2 = (p : ℚ_[p]) ^ (2 * k) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm]; norm_cast
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      rw [hpk]
      calc (p : ℚ_[p]) ^ (2 * k) * ((x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(2 * k)))
          = (x : ℚ_[p]) * ((p : ℚ_[p]) ^ (2 * k) * (p : ℚ_[p]) ^ (-(2 * k))) := by ring
        _ = (x : ℚ_[p]) := by rw [← zpow_add₀ hp0, add_neg_cancel, zpow_zero, mul_one]
    · rintro ⟨y, rfl⟩
      change Φ (y ^ 2) = 1
      rw [map_pow, sq]
      have hadd2 (z : ZMod 2) : z + z = 0 := by fin_cases z <;> decide
      change Multiplicative.ofAdd (Multiplicative.toAdd (Φ y) + Multiplicative.toAdd (Φ y)) =
        Multiplicative.ofAdd (0, 0)
      exact congr_arg Multiplicative.ofAdd (Prod.ext (hadd2 _) (hadd2 _))
  let eqv : (ℚ_[p]ˣ ⧸ (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj)
  constructor
  · rw [Nat.card_congr eqv.toEquiv]; simp [Nat.card_eq_fintype_card]
  · have hsq_mem (χ : ℚ_[p]ˣ →* ℂˣ) (hχ2 : χ ^ 2 = 1) (x : ℚ_[p]ˣ) : χ (x ^ 2) = 1 := by
      simpa [MonoidHom.pow_apply, map_pow] using congr_arg (fun φ : ℚ_[p]ˣ →* ℂˣ => φ x) hχ2
    have hker_mem (χ : ℚ_[p]ˣ →* ℂˣ) (hχ2 : χ ^ 2 = 1) (y : ℚ_[p]ˣ) (hy : Φ y = 1) : χ y = 1 := by
      have hy' : y ∈ (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range := hker ▸ (show y ∈ Φ.ker from hy)
      obtain ⟨z, rfl⟩ := hy'; exact hsq_mem χ hχ2 z
    let toBool (c : ℂˣ) : Bool := decide ((c : ℂ) = 1)
    let fromBool (b : Bool) : ℂˣ := if b then 1 else -1
    have hbf (c : ℂˣ) (hc : c ^ 2 = 1) : fromBool (toBool c) = c := by
      have hsq : (c : ℂ) ^ 2 = 1 := by simpa using congr_arg Units.val hc
      by_cases h1 : (c : ℂ) = 1
      · change (if decide ((c : ℂ) = 1) then (1 : ℂˣ) else -1) = c
        rw [decide_eq_true h1, if_pos rfl]; exact Units.ext h1.symm
      · have hm1 : (c : ℂ) = -1 := (sq_eq_one_iff.mp hsq).resolve_left h1
        change (if decide ((c : ℂ) = 1) then (1 : ℂˣ) else -1) = c
        rw [decide_eq_false h1, if_neg (by decide)]; exact Units.ext hm1.symm
    let toPair : {χ : ℚ_[p]ˣ →* ℂˣ // χ ^ 2 = 1 ∧ χ ≠ 1} →
        {b : Bool × Bool // b ≠ (true, true)} := fun ⟨χ, hχ2, hχne⟩ =>
      ⟨(toBool (χ pQ), toBool (χ uQ)), by
        intro htrue; apply hχne
        have hp1 : χ pQ = 1 := Units.ext (of_decide_eq_true (congr_arg Prod.fst htrue))
        have hu1 : χ uQ = 1 := Units.ext (of_decide_eq_true (congr_arg Prod.snd htrue))
        ext x
        have hcase : ∀ a b : ZMod 2, Φ x = Multiplicative.ofAdd (a, b) → χ x = 1 := by
          intro a b hab; fin_cases a <;> fin_cases b
          · exact hker_mem χ hχ2 x hab
          · have h1 := hker_mem χ hχ2 (x * uQ⁻¹) (by
              rw [map_mul, map_inv, hab, hΦ_u]; exact mul_inv_cancel _)
            rw [map_mul, map_inv, hu1, inv_one, mul_one] at h1; exact h1
          · have h1 := hker_mem χ hχ2 (x * pQ⁻¹) (by
              rw [map_mul, map_inv, hab, hΦ_p]; exact mul_inv_cancel _)
            rw [map_mul, map_inv, hp1, inv_one, mul_one] at h1; exact h1
          · have h1 := hker_mem χ hχ2 (x * (pQ * uQ)⁻¹) (by
              rw [map_mul, map_inv, map_mul, hab, hΦ_p, hΦ_u, ← ofAdd_add]; exact mul_inv_cancel _)
            rw [map_mul, map_inv, map_mul, hp1, hu1, mul_one, inv_one, mul_one] at h1; exact h1
        exact congr_arg Units.val (hcase (Φ x).toAdd.1 (Φ x).toAdd.2 rfl)⟩
    let mkChar (b : Bool × Bool) : ℚ_[p]ˣ →* ℂˣ :=
      { toFun := fun x =>
          (if (Φ x).toAdd.1 = 1 then fromBool b.1 else 1) *
          (if (Φ x).toAdd.2 = 1 then fromBool b.2 else 1)
        map_one' := by simp
        map_mul' := fun x y => by
          have hadd (c : Bool) (r s : ZMod 2) :
              (if r + s = 1 then fromBool c else 1) =
              (if r = 1 then fromBool c else 1) * (if s = 1 then fromBool c else 1) := by
            have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            have h01 : ((0 : ZMod 2) = 1) = False := by decide
            rcases hz r with rfl | rfl <;> rcases hz s with rfl | rfl <;>
              simp only [add_zero, zero_add, h11, h01, ite_true, ite_false, mul_one, one_mul] <;>
              cases c <;> simp [fromBool]
          have h1 : (Φ (x * y)).toAdd.1 = (Φ x).toAdd.1 + (Φ y).toAdd.1 := by
            rw [map_mul, toAdd_mul]; rfl
          have h2 : (Φ (x * y)).toAdd.2 = (Φ x).toAdd.2 + (Φ y).toAdd.2 := by
            rw [map_mul, toAdd_mul]; rfl
          rw [h1, h2, hadd, hadd]; ac_rfl }
    let fromPair : {b : Bool × Bool // b ≠ (true, true)} →
        {χ : ℚ_[p]ˣ →* ℂˣ // χ ^ 2 = 1 ∧ χ ≠ 1} := fun ⟨b, hb⟩ =>
      ⟨mkChar b, by
        constructor
        · ext x
          rw [MonoidHom.pow_apply, sq]
          have hfb (c : Bool) : fromBool c * fromBool c = 1 := by cases c <;> simp [fromBool]
          have hsqx : mkChar b x * mkChar b x = 1 := by
            change ((if (Φ x).toAdd.1 = 1 then fromBool b.1 else 1) *
                    (if (Φ x).toAdd.2 = 1 then fromBool b.2 else 1)) *
                   ((if (Φ x).toAdd.1 = 1 then fromBool b.1 else 1) *
                    (if (Φ x).toAdd.2 = 1 then fromBool b.2 else 1)) = 1
            by_cases h1 : (Φ x).toAdd.1 = 1 <;> by_cases h2 : (Φ x).toAdd.2 = 1 <;>
              simp [h1, h2, hfb]
            rw [mul_mul_mul_comm, hfb, hfb, one_mul]
          exact congr_arg Units.val hsqx
        · intro h1; apply hb
          have hp1 := congr_arg (fun φ : ℚ_[p]ˣ →* ℂˣ => φ pQ) h1
          have hu1 := congr_arg (fun φ : ℚ_[p]ˣ →* ℂˣ => φ uQ) h1
          simp only [mkChar, MonoidHom.coe_mk, OneHom.coe_mk, hΦ_p, hΦ_u, toAdd_ofAdd,
            ite_true, show (0 : ZMod 2) ≠ 1 by decide, ite_false, mul_one, one_mul,
            MonoidHom.one_apply] at hp1 hu1
          cases hb1 : b.1 <;> cases hb2 : b.2
          · rw [hb1] at hp1; simp [fromBool] at hp1
          · rw [hb1] at hp1; simp [fromBool] at hp1
          · rw [hb2] at hu1; simp [fromBool] at hu1
          · exact Prod.ext hb1 hb2⟩
    let eqvC : {χ : ℚ_[p]ˣ →* ℂˣ // χ ^ 2 = 1 ∧ χ ≠ 1} ≃
        {b : Bool × Bool // b ≠ (true, true)} :=
      { toFun := toPair
        invFun := fromPair
        left_inv := fun ⟨χ, hχ2, _⟩ => by
          apply Subtype.ext; ext x
          have hbp : fromBool (toBool (χ pQ)) = χ pQ :=
            hbf _ (by simpa [MonoidHom.pow_apply] using congr_arg (fun φ : ℚ_[p]ˣ →* ℂˣ => φ pQ) hχ2)
          have hbu : fromBool (toBool (χ uQ)) = χ uQ :=
            hbf _ (by simpa [MonoidHom.pow_apply] using congr_arg (fun φ : ℚ_[p]ˣ →* ℂˣ => φ uQ) hχ2)
          have hcase : ∀ a b : ZMod 2, Φ x = Multiplicative.ofAdd (a, b) →
              (if a = 1 then χ pQ else 1) * (if b = 1 then χ uQ else 1) = χ x := by
            intro a b hab; fin_cases a <;> fin_cases b
            · simp; exact (hker_mem χ hχ2 x hab).symm
            · simp; have h1 := hker_mem χ hχ2 (x * uQ⁻¹) (by
                rw [map_mul, map_inv, hab, hΦ_u]; exact mul_inv_cancel _)
              rw [map_mul, map_inv] at h1; exact (eq_of_mul_inv_eq_one h1).symm
            · simp; have h1 := hker_mem χ hχ2 (x * pQ⁻¹) (by
                rw [map_mul, map_inv, hab, hΦ_p]; exact mul_inv_cancel _)
              rw [map_mul, map_inv] at h1; exact (eq_of_mul_inv_eq_one h1).symm
            · simp; have h1 := hker_mem χ hχ2 (x * (pQ * uQ)⁻¹) (by
                rw [map_mul, map_inv, map_mul, hab, hΦ_p, hΦ_u, ← ofAdd_add]; exact mul_inv_cancel _)
              rw [map_mul, map_inv, map_mul] at h1; exact (eq_of_mul_inv_eq_one h1).symm
          change ((if (Φ x).toAdd.1 = 1 then fromBool (toBool (χ pQ)) else 1) *
            (if (Φ x).toAdd.2 = 1 then fromBool (toBool (χ uQ)) else 1) : ℂ) = (χ x : ℂ)
          rw [hbp, hbu]; exact congr_arg Units.val (hcase (Φ x).toAdd.1 (Φ x).toAdd.2 rfl)
        right_inv := fun ⟨⟨b1, b2⟩, _⟩ => by
          apply Subtype.ext; apply Prod.ext
          · change toBool (mkChar (b1, b2) pQ) = b1
            simp only [mkChar, MonoidHom.coe_mk, OneHom.coe_mk, hΦ_p, toAdd_ofAdd,
              ite_true, show (0 : ZMod 2) ≠ 1 by decide, ite_false, mul_one]
            cases b1 <;> simp [toBool, fromBool]
          · change toBool (mkChar (b1, b2) uQ) = b2
            simp only [mkChar, MonoidHom.coe_mk, OneHom.coe_mk, hΦ_u, toAdd_ofAdd,
              ite_true, show (0 : ZMod 2) ≠ 1 by decide, ite_false, one_mul]
            cases b2 <;> simp [toBool, fromBool] }
    rw [Nat.card_congr eqvC]; simp [Nat.card_eq_fintype_card]

/-! ### 5. Trivial subrepresentation for `χ = 1` -/

private lemma trivial_subrep {F : Type} [Field F] :
    IsReducibleGL (1 : Fˣ →* ℂˣ) 1 ∧ IsReducibleSL (1 : Fˣ →* ℂˣ) := by
  classical
  constructor
  · let oneG : IndGL (1 : Fˣ →* ℂˣ) 1 := ⟨fun _ => 1, fun _ _ _ => by simp⟩
    let W : Submodule ℂ (IndGL (1 : Fˣ →* ℂˣ) 1) := Submodule.span ℂ {oneG}
    refine ⟨W, ?_, ?_, ?_⟩
    · intro hb
      have hmem : oneG ∈ W := Submodule.subset_span (Set.mem_singleton _)
      rw [hb, Submodule.mem_bot] at hmem
      have := congr_fun (congr_arg Subtype.val hmem) 1; norm_num [oneG] at this
    · intro ht
      let f0 : IndGL (1 : Fˣ →* ℂˣ) 1 :=
        ⟨fun g => if IsUpperGL g then 1 else 0, fun b g hb => by
          simp only [MonoidHom.one_apply, Units.val_one, one_mul]
          congr 1; exact propext ⟨fun h => by
            simpa using upper_mul_closed b⁻¹ (b * g) (upper_inv_closed b hb) h,
            fun h => upper_mul_closed b g hb h⟩⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (ht.symm ▸ Submodule.mem_top : f0 ∈ W)
      have h1 := congr_fun (congr_arg Subtype.val hc) 1
      have hw := congr_fun (congr_arg Subtype.val hc) (weylGL F)
      have h1u : IsUpperGL (1 : GL2 F) := by simp [IsUpperGL]
      have hwn : ¬ IsUpperGL (weylGL F) := by
        simp [IsUpperGL, weylGL, weylSL, Matrix.SpecialLinearGroup.toGL]
      simp [oneG, f0, h1u, hwn] at h1 hw
      exact one_ne_zero (h1.symm.trans hw)
    · intro h f hf
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
      exact Submodule.mem_span_singleton.mpr ⟨c, by ext g; simp [rActGL, oneG]⟩
  · let oneS : IndSL (1 : Fˣ →* ℂˣ) := ⟨fun _ => 1, fun _ _ _ => by simp⟩
    let W : Submodule ℂ (IndSL (1 : Fˣ →* ℂˣ)) := Submodule.span ℂ {oneS}
    refine ⟨W, ?_, ?_, ?_⟩
    · intro hb
      have hmem : oneS ∈ W := Submodule.subset_span (Set.mem_singleton _)
      rw [hb, Submodule.mem_bot] at hmem
      have := congr_fun (congr_arg Subtype.val hmem) 1; norm_num [oneS] at this
    · intro ht
      let f0 : IndSL (1 : Fˣ →* ℂˣ) :=
        ⟨fun g => if IsUpperSL g then 1 else 0, fun b g hb => by
          simp only [MonoidHom.one_apply, Units.val_one, one_mul]
          congr 1; exact propext ⟨fun h => by
              have h1 := upper_mul_closed (Matrix.SpecialLinearGroup.toGL b)⁻¹
                (Matrix.SpecialLinearGroup.toGL (b * g)) (upper_inv_closed _ hb) h
              rw [← map_inv, ← map_mul, inv_mul_cancel_left] at h1; exact h1,
            fun h => upper_mul_closed (Matrix.SpecialLinearGroup.toGL b)
              (Matrix.SpecialLinearGroup.toGL g) hb h⟩⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (ht.symm ▸ Submodule.mem_top : f0 ∈ W)
      have h1 := congr_fun (congr_arg Subtype.val hc) 1
      have hw := congr_fun (congr_arg Subtype.val hc) (weylSL F)
      have h1u : IsUpperSL (1 : SL2 F) := by simp [IsUpperSL]
      have hwn : ¬ IsUpperSL (weylSL F) := by simp [IsUpperSL, weylSL]
      simp [oneS, f0, h1u, hwn] at h1 hw
      exact one_ne_zero (h1.symm.trans hw)
    · intro h f hf
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
      exact Submodule.mem_span_singleton.mpr ⟨c, by ext g; simp [rActSL, oneS]⟩

/-! ### 6. Complete finite-field Mackey classification for `SL_2(F)` -/

private lemma sl_upper_mul {F : Type} [Field F] (b₁ b₂ : SL2 F)
    (h₁ : IsUpperSL b₁) (h₂ : IsUpperSL b₂) : IsUpperSL (b₁ * b₂) :=
  upper_mul_closed (Matrix.SpecialLinearGroup.toGL b₁) (Matrix.SpecialLinearGroup.toGL b₂) h₁ h₂

private lemma sl_upper_inv {F : Type} [Field F] (b : SL2 F) (hb : IsUpperSL b) :
    IsUpperSL b⁻¹ :=
  upper_inv_closed (Matrix.SpecialLinearGroup.toGL b) hb

private lemma weyl_unip_val {F : Type} [Field F] (y : F) :
    (weylSL F * unipSL y).val = !![0, -1; 1, y] := by
  ext i j
  change ((weylSL F).val * (unipSL y).val) i j = !![0, -1; 1, y] i j
  fin_cases i <;> fin_cases j <;>
    simp [weylSL, unipSL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl_not_upper_weyl_unip {F : Type} [Field F] (x : F) :
    ¬ IsUpperSL (weylSL F * unipSL x) := by
  change (weylSL F * unipSL x).val 1 0 ≠ 0
  rw [weyl_unip_val]; simp

private def sl_rLin {F : Type} [Field F] (χ : Fˣ →* ℂˣ) (h : SL2 F) :
    IndSL χ →ₗ[ℂ] IndSL χ where
  toFun f := ⟨rActSL h f.val, fun b g hb => by
    change f.val (b * g * h) = _
    rw [mul_assoc]; exact f.prop b (g * h) hb⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sl_basis_decomp {F : Type} [Field F] [Fintype F] [DecidableEq F] (χ : Fˣ →* ℂˣ) :
    ∃ (f0 : IndSL χ) (fx : F → IndSL χ),
      f0.val 1 = 1 ∧ (∀ x : F, f0.val (weylSL F * unipSL x) = 0) ∧
      (∀ x : F, (fx x).val 1 = 0 ∧ ∀ y : F, (fx x).val (weylSL F * unipSL y) = if y = x then 1 else 0) ∧
      (∀ f : IndSL χ, f = f.val 1 • f0 + ∑ x : F, f.val (weylSL F * unipSL x) • fx x) := by
  classical
  let f0 : IndSL χ :=
    ⟨fun g => if h : IsUpperSL g then (χ (slDiag0 g h) : ℂ) else 0, fun b g hb => by
      by_cases hg : IsUpperSL g
      · have hbg := sl_upper_mul b g hb hg
        simp only [dif_pos hg, dif_pos hbg]
        have hd : slDiag0 (b * g) hbg = slDiag0 b hb * slDiag0 g hg :=
          upper_mul_diag0 (Matrix.SpecialLinearGroup.toGL b) (Matrix.SpecialLinearGroup.toGL g) hb hg hbg
        rw [hd, map_mul, Units.val_mul]
      · have hbg : ¬ IsUpperSL (b * g) := fun h => hg (by
          simpa using sl_upper_mul b⁻¹ (b * g) (sl_upper_inv b hb) h)
        simp [dif_neg hg, dif_neg hbg]⟩
  let fx (x : F) : IndSL χ :=
    ⟨fun g => if h : g.val 1 0 ≠ 0 ∧ g.val 1 1 / g.val 1 0 = x
        then (χ (Units.mk0 (g.val 1 0) h.1)⁻¹ : ℂ) else 0, fun b g hb => by
      have h10 : (b * g).val 1 0 = b.val 1 1 * g.val 1 0 := by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        rw [show b.val 1 0 = 0 from hb]; ring
      have h11 : (b * g).val 1 1 = b.val 1 1 * g.val 1 1 := by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        rw [show b.val 1 0 = 0 from hb]; ring
      have hbd : b.val 0 0 * b.val 1 1 = 1 := by
        have := sl_det_val b; rw [hb, mul_zero, sub_zero] at this; exact this
      have hb11_ne : b.val 1 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hbd; exact zero_ne_one hbd
      have hcond : ((b * g).val 1 0 ≠ 0 ∧ (b * g).val 1 1 / (b * g).val 1 0 = x) ↔
          (g.val 1 0 ≠ 0 ∧ g.val 1 1 / g.val 1 0 = x) := by
        rw [h10, h11, mul_div_mul_left _ _ hb11_ne]; simp [hb11_ne]
      by_cases hg : g.val 1 0 ≠ 0 ∧ g.val 1 1 / g.val 1 0 = x
      · have hbg := hcond.mpr hg
        simp only [dif_pos hg, dif_pos hbg]
        have hu : (Units.mk0 ((b * g).val 1 0) hbg.1)⁻¹ =
            slDiag0 b hb * (Units.mk0 (g.val 1 0) hg.1)⁻¹ := by
          apply Units.ext
          change ((b * g).val 1 0)⁻¹ = b.val 0 0 * (g.val 1 0)⁻¹
          rw [h10, mul_inv_rev, inv_eq_of_mul_eq_one_left hbd, mul_comm]
        rw [hu, map_mul, Units.val_mul]
      · have hbg : ¬ ((b * g).val 1 0 ≠ 0 ∧ (b * g).val 1 1 / (b * g).val 1 0 = x) :=
          mt hcond.mp hg
        dsimp only; rw [dif_neg hg, dif_neg hbg, mul_zero]⟩
  have hf01 : f0.val 1 = 1 := by
    have h1u : IsUpperSL (1 : SL2 F) := by simp [IsUpperSL]
    change (if h : IsUpperSL (1 : SL2 F) then (χ (slDiag0 1 h) : ℂ) else 0) = 1
    rw [dif_pos h1u, show slDiag0 (1 : SL2 F) h1u = 1 from Units.ext (by simp [slDiag0]),
      map_one, Units.val_one]
  have hf0w (x : F) : f0.val (weylSL F * unipSL x) = 0 := dif_neg (sl_not_upper_weyl_unip x)
  have hfx1 (x : F) : (fx x).val 1 = 0 := by
    change (if h : (1 : SL2 F).val 1 0 ≠ 0 ∧ _ then _ else 0) = 0; simp
  have hfxw (x y : F) : (fx x).val (weylSL F * unipSL y) = if y = x then 1 else 0 := by
    have h10 : (weylSL F * unipSL y).val 1 0 = 1 := by rw [weyl_unip_val]; rfl
    have h11 : (weylSL F * unipSL y).val 1 1 = y := by rw [weyl_unip_val]; rfl
    change (if h : (weylSL F * unipSL y).val 1 0 ≠ 0 ∧
        (weylSL F * unipSL y).val 1 1 / (weylSL F * unipSL y).val 1 0 = x
      then (χ (Units.mk0 ((weylSL F * unipSL y).val 1 0) h.1)⁻¹ : ℂ) else 0) =
      if y = x then 1 else 0
    by_cases hyx : y = x
    · rw [if_pos hyx, dif_pos ⟨by rw [h10]; exact one_ne_zero, by rw [h10, h11, div_one, hyx]⟩]
      rw [show (Units.mk0 ((weylSL F * unipSL y).val 1 0) _)⁻¹ = 1 from
        Units.ext (by simp [h10]), map_one, Units.val_one]
    · rw [if_neg hyx, dif_neg (fun h => hyx (by have h2 := h.2; rw [h10, h11, div_one] at h2; exact h2))]
  refine ⟨f0, fx, hf01, hf0w, fun x => ⟨hfx1 x, hfxw x⟩, fun f => ?_⟩
  ext g
  set rhs : IndSL χ := f.val 1 • f0 + ∑ x : F, f.val (weylSL F * unipSL x) • fx x
  have heval (h : SL2 F) :
      rhs.val h = f.val 1 * f0.val h + ∑ x : F, f.val (weylSL F * unipSL x) * (fx x).val h := by
    simp only [rhs, Submodule.coe_add, Submodule.coe_smul_of_tower, AddSubmonoidClass.coe_finsetSum,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have h1_eq : f.val 1 = rhs.val 1 := by
    rw [heval, hf01, mul_one, Finset.sum_eq_zero (fun x _ => by rw [hfx1, mul_zero]), add_zero]
  have hw_eq (y : F) : f.val (weylSL F * unipSL y) = rhs.val (weylSL F * unipSL y) := by
    rw [heval, hf0w, mul_zero, zero_add, Finset.sum_eq_single y]
    · rw [hfxw, if_pos rfl, mul_one]
    · intro x _ hxy; rw [hfxw, if_neg hxy.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ y) h
  rcases sl_bruhat g with hg | ⟨b, y, hb, rfl⟩
  · have h1 := f.prop g 1 hg; have h2 := rhs.prop g 1 hg
    rw [mul_one] at h1 h2; rw [h1, h2, h1_eq]
  · have h1 := f.prop b (weylSL F * unipSL y) hb
    have h2 := rhs.prop b (weylSL F * unipSL y) hb
    rw [mul_assoc, h1, h2, hw_eq y]

private lemma finite_field_iff {F : Type} [Field F] [Fintype F] (χ : Fˣ →* ℂˣ)
    (_hchar : ringChar F ≠ 2) : IsReducibleSL χ ↔ χ ^ 2 = 1 := by
  classical
  constructor
  · intro ⟨W, hWne, hWtop, hWinv⟩
    by_contra hχ2
    have hex_t : ∃ t : Fˣ, (χ t : ℂ) ^ 2 ≠ 1 := by
      by_contra hall; push Not at hall; apply hχ2; ext t
      simpa [MonoidHom.pow_apply, pow_two] using hall t
    obtain ⟨t, ht⟩ := hex_t
    obtain ⟨f0, fx, hf01, hf0w, hfx, hdecomp⟩ := sl_basis_decomp χ
    have hEnd_scalar (L : IndSL χ →ₗ[ℂ] IndSL χ)
        (hL : ∀ h f, L (sl_rLin χ h f) = sl_rLin χ h (L f)) :
        ∃ c : ℂ, L = c • LinearMap.id := by
      let dt : SL2 F := ⟨!![(t : F), 0; 0, (t : F)⁻¹], by rw [Matrix.det_fin_two]; simp [t.ne_zero]⟩
      let dti : SL2 F := ⟨!![(t : F)⁻¹, 0; 0, (t : F)], by rw [Matrix.det_fin_two]; simp [t.ne_zero]⟩
      have hdt_up : IsUpperSL dt := by simp [IsUpperSL, dt]
      have hdti_up : IsUpperSL dti := by simp [IsUpperSL, dti]
      have hdt0 : slDiag0 dt hdt_up = t := Units.ext (by simp [slDiag0, dt])
      have hdti0 : slDiag0 dti hdti_up = t⁻¹ := Units.ext (by simp [slDiag0, dti])
      have hunip_up (x : F) : IsUpperSL (unipSL x) := by simp [IsUpperSL, unipSL]
      have hunip0 (x : F) : slDiag0 (unipSL x) (hunip_up x) = 1 :=
        Units.ext (by simp [slDiag0, unipSL])
      have hshift (x : F) : sl_rLin χ (unipSL (-x)) (fx 0) = fx x := by
        rw [hdecomp (sl_rLin χ (unipSL (-x)) (fx 0))]
        have h1 : (sl_rLin χ (unipSL (-x)) (fx 0)).val 1 = 0 := by
          have hval : (sl_rLin χ (unipSL (-x)) (fx 0)).val 1 = (fx 0).val (unipSL (-x) * 1) := by
            change (fx 0).val (1 * unipSL (-x)) = _; rw [one_mul, mul_one]
          rw [hval, (fx 0).prop _ _ (hunip_up (-x)), (hfx 0).1, mul_zero]
        rw [h1, zero_smul, zero_add, Finset.sum_eq_single x]
        · have hv : (sl_rLin χ (unipSL (-x)) (fx 0)).val (weylSL F * unipSL x) = 1 := by
            have hmul : weylSL F * unipSL x * unipSL (-x) = weylSL F * unipSL 0 := by
              ext i j
              change ((weylSL F * unipSL x).val * (unipSL (-x)).val) i j = (weylSL F * unipSL 0).val i j
              rw [weyl_unip_val, weyl_unip_val]
              fin_cases i <;> fin_cases j <;> simp [unipSL, Matrix.mul_apply, Fin.sum_univ_two]
            change (fx 0).val (weylSL F * unipSL x * unipSL (-x)) = 1
            rw [hmul, (hfx 0).2 0, if_pos rfl]
          rw [hv, one_smul]
        · intro y _ hyx
          have hv : (sl_rLin χ (unipSL (-x)) (fx 0)).val (weylSL F * unipSL y) = 0 := by
            have hmul : weylSL F * unipSL y * unipSL (-x) = weylSL F * unipSL (y - x) := by
              ext i j
              change ((weylSL F * unipSL y).val * (unipSL (-x)).val) i j = (weylSL F * unipSL (y - x)).val i j
              rw [weyl_unip_val, weyl_unip_val]
              fin_cases i <;> fin_cases j <;> simp [unipSL, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
              exact add_comm _ _
            change (fx 0).val (weylSL F * unipSL y * unipSL (-x)) = 0
            rw [hmul, (hfx 0).2 (y - x), if_neg (sub_ne_zero.mpr hyx)]
          rw [hv, zero_smul]
        · intro h; exact absurd (Finset.mem_univ x) h
      have hcomm_dt (y : F) :
          weylSL F * unipSL y * dt = dti * (weylSL F * unipSL (y * (t : F)⁻¹ * (t : F)⁻¹)) := by
        ext i j
        change ((weylSL F * unipSL y).val * dt.val) i j =
          (dti.val * (weylSL F * unipSL (y * (t : F)⁻¹ * (t : F)⁻¹)).val) i j
        rw [weyl_unip_val, weyl_unip_val]
        fin_cases i <;> fin_cases j <;> simp [dt, dti, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [t.ne_zero]
      have hdt_fx0 : sl_rLin χ dt (fx 0) = (χ t⁻¹ : ℂ) • fx 0 := by
        rw [hdecomp (sl_rLin χ dt (fx 0))]
        have h1 : (sl_rLin χ dt (fx 0)).val 1 = 0 := by
          have hval : (sl_rLin χ dt (fx 0)).val 1 = (fx 0).val (dt * 1) := by
            change (fx 0).val (1 * dt) = _; rw [one_mul, mul_one]
          rw [hval, (fx 0).prop _ _ hdt_up, (hfx 0).1, mul_zero]
        rw [h1, zero_smul, zero_add, Finset.sum_eq_single 0]
        · have hv : (sl_rLin χ dt (fx 0)).val (weylSL F * unipSL 0) = (χ t⁻¹ : ℂ) := by
            change (fx 0).val (weylSL F * unipSL 0 * dt) = _
            rw [hcomm_dt 0, zero_mul, zero_mul, (fx 0).prop _ _ hdti_up, hdti0,
              (hfx 0).2 0, if_pos rfl, mul_one]
          rw [hv]
        · intro y _ hy0
          have hv : (sl_rLin χ dt (fx 0)).val (weylSL F * unipSL y) = 0 := by
            change (fx 0).val (weylSL F * unipSL y * dt) = 0
            rw [hcomm_dt y, (fx 0).prop _ _ hdti_up, (hfx 0).2 _,
              if_neg (mul_ne_zero (mul_ne_zero hy0 (inv_ne_zero t.ne_zero)) (inv_ne_zero t.ne_zero)),
              mul_zero]
          rw [hv, zero_smul]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hLfx0_zero : (L (fx 0)).val 1 = 0 := by
        have h1 : (χ t⁻¹ : ℂ) * (L (fx 0)).val 1 = (L (sl_rLin χ dt (fx 0))).val 1 := by
          rw [hdt_fx0, map_smul]; rfl
        have h2 : (L (sl_rLin χ dt (fx 0))).val 1 = (χ t : ℂ) * (L (fx 0)).val 1 := by
          rw [hL]
          have hval : (sl_rLin χ dt (L (fx 0))).val 1 = (L (fx 0)).val (dt * 1) := by
            change (L (fx 0)).val (1 * dt) = _; rw [one_mul, mul_one]
          rw [hval, (L (fx 0)).prop _ _ hdt_up, hdt0]
        have heq := h1.trans h2
        have hmul := congr_arg (fun z : ℂ => (χ t : ℂ) * z) heq
        have hti : (χ t : ℂ) * (χ t⁻¹ : ℂ) = 1 := by
          rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        have hzero : ((χ t : ℂ) ^ 2 - 1) * (L (fx 0)).val 1 = 0 := by
          linear_combination -hmul + (L (fx 0)).val 1 * hti
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht)
      have hLfx_zero (x : F) : (L (fx x)).val 1 = 0 := by
        rw [← hshift x, hL]
        have hval : (sl_rLin χ (unipSL (-x)) (L (fx 0))).val 1 = (L (fx 0)).val (unipSL (-x) * 1) := by
          change (L (fx 0)).val (1 * unipSL (-x)) = _; rw [one_mul, mul_one]
        rw [hval, (L (fx 0)).prop _ _ (hunip_up (-x)), hunip0 (-x), map_one, Units.val_one,
          one_mul, hLfx0_zero]
      let c : ℂ := (L f0).val 1
      refine ⟨c, ?_⟩
      have hL1 (f : IndSL χ) : (L f).val 1 = c * f.val 1 := by
        conv_lhs => rw [hdecomp f]
        rw [map_add, map_smul, map_sum]
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, AddSubmonoidClass.coe_finsetSum,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_smul, hLfx_zero,
          mul_zero, Finset.sum_const_zero, add_zero]
        ring
      ext f g
      have hstep : (L f).val g = (L (sl_rLin χ g f)).val 1 := by
        rw [hL]; change (L f).val g = (L f).val (1 * g); rw [one_mul]
      rw [hstep, hL1]; change c * f.val (1 * g) = c * f.val g; rw [one_mul]
    obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
    let π : IndSL χ →ₗ[ℂ] IndSL χ := W.subtype.comp (Submodule.projectionOnto W U hcompl)
    let cardG : ℂ := (Fintype.card (SL2 F) : ℂ)
    have hcardG_ne : cardG ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let P : IndSL χ →ₗ[ℂ] IndSL χ :=
      cardG⁻¹ • ∑ g : SL2 F, (sl_rLin χ g⁻¹).comp (π.comp (sl_rLin χ g))
    have hP_equiv (h : SL2 F) (f : IndSL χ) : P (sl_rLin χ h f) = sl_rLin χ h (P f) := by
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
        map_sum]
      congr 1
      refine (Equiv.sum_comp (Equiv.mulRight h⁻¹) _).symm.trans (Finset.sum_congr rfl fun g _ => ?_)
      simp only [Equiv.coe_mulRight]
      ext x
      have ha : sl_rLin χ (g * h⁻¹) (sl_rLin χ h f) = sl_rLin χ g f := by
        ext y; change f.val (y * (g * h⁻¹) * h) = f.val (y * g); simp [mul_assoc]
      rw [ha]
      change (π (sl_rLin χ g f)).val (x * (g * h⁻¹)⁻¹) = (π (sl_rLin χ g f)).val (x * h * g⁻¹)
      simp [mul_inv_rev, mul_assoc]
    obtain ⟨c, hc⟩ := hEnd_scalar P hP_equiv
    have hPW (f : IndSL χ) : P f ∈ W := by
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      refine W.smul_mem _ (W.sum_mem fun g _ => hWinv g⁻¹ _ (Submodule.projectionOnto W U hcompl _).prop)
    have hP_fix (w : IndSL χ) (hw : w ∈ W) : P w = w := by
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      have hterm (g : SL2 F) : sl_rLin χ g⁻¹ (π (sl_rLin χ g w)) = w := by
        have hgw : sl_rLin χ g w ∈ W := hWinv g w hw
        have hπ : π (sl_rLin χ g w) = sl_rLin χ g w :=
          congr_arg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨sl_rLin χ g w, hgw⟩)
        rw [hπ]; ext x; change w.val (x * g⁻¹ * g) = w.val x; simp [mul_assoc]
      simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      change (cardG⁻¹ * cardG) • w = w
      rw [inv_mul_cancel₀ hcardG_ne, one_smul]
    have hex_w : ∃ w ∈ W, w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hWne (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℂ).mpr (hall x hx))
    obtain ⟨w, hw, hwne⟩ := hex_w
    have hcw : c • w = w := by
      have := hP_fix w hw
      rw [hc, LinearMap.smul_apply, LinearMap.id_apply] at this; exact this
    have hc1 : c = 1 := by
      have hsub : (c - 1) • w = 0 := by
        ext g
        change (c - 1) * w.val g = 0
        rw [sub_mul, one_mul]
        exact sub_eq_zero.mpr (congr_arg (fun f : IndSL χ => f.val g) hcw)
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hwne)
    apply hWtop; rw [Submodule.eq_top_iff']; intro f
    have := hPW f; rw [hc, hc1, one_smul, LinearMap.id_apply] at this; exact this
  · intro hχ2
    by_cases hχ1 : χ = 1
    · rw [hχ1]; exact trivial_subrep.2
    · obtain ⟨f0, _, hf01, hf0w, _, _⟩ := sl_basis_decomp χ
      have hχ_inv (t : Fˣ) : χ t⁻¹ = χ t := by
        have hsq : χ t * χ t = 1 := by
          simpa [MonoidHom.pow_apply, sq] using congr_arg (fun φ : Fˣ →* ℂˣ => φ t) hχ2
        rw [map_inv]
        exact inv_eq_of_mul_eq_one_left hsq
      have hT_mem (f : IndSL χ) :
          (fun g => ∑ x : F, f.val (weylSL F * unipSL x * g)) ∈ IndSL χ := by
        intro b g hb
        set t : Fˣ := slDiag0 b hb
        set y : F := b.val 0 1
        have hbd : b.val 0 0 * b.val 1 1 = 1 := by
          have := sl_det_val b; rw [hb, mul_zero, sub_zero] at this; exact this
        have hb11 : b.val 1 1 = (t : F)⁻¹ := eq_inv_of_mul_eq_one_right hbd
        let dti : SL2 F := ⟨!![(t : F)⁻¹, 0; 0, (t : F)], by rw [Matrix.det_fin_two]; simp [t.ne_zero]⟩
        have hdti_up : IsUpperSL dti := by simp [IsUpperSL, dti]
        have hdti0 : slDiag0 dti hdti_up = t⁻¹ := Units.ext (by simp [slDiag0, dti])
        have hcomm (x : F) :
            weylSL F * unipSL x * b =
            dti * (weylSL F * unipSL ((t : F)⁻¹ * y + (t : F)⁻¹ * (t : F)⁻¹ * x)) := by
          ext i j
          change ((weylSL F * unipSL x).val * b.val) i j =
            (dti.val * (weylSL F * unipSL ((t : F)⁻¹ * y + (t : F)⁻¹ * (t : F)⁻¹ * x)).val) i j
          rw [weyl_unip_val, weyl_unip_val]
          fin_cases i <;> fin_cases j <;>
            simp [dti, Matrix.mul_apply, Fin.sum_univ_two, show b.val 1 0 = 0 from hb, hb11, t, slDiag0]
          have hb00 : b.val 0 0 ≠ 0 := t.ne_zero
          change b.val 0 1 + x * (b.val 0 0)⁻¹ =
            b.val 0 0 * ((b.val 0 0)⁻¹ * b.val 0 1 + (b.val 0 0)⁻¹ * (b.val 0 0)⁻¹ * x)
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hb00, one_mul,
            ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb00, one_mul, mul_comm x]
        dsimp only
        rw [Finset.mul_sum]
        let e : F ≃ F :=
          { toFun := fun x => (t : F)⁻¹ * y + (t : F)⁻¹ * (t : F)⁻¹ * x
            invFun := fun z => (t : F) * (t : F) * (z - (t : F)⁻¹ * y)
            left_inv := fun x => by field_simp [t.ne_zero]; ring
            right_inv := fun z => by field_simp [t.ne_zero]; ring }
        calc ∑ x : F, f.val (weylSL F * unipSL x * (b * g))
            = ∑ x : F, (χ t : ℂ) * f.val (weylSL F * unipSL (e x) * g) :=
              Finset.sum_congr rfl fun x _ => by
                rw [← mul_assoc (weylSL F * unipSL x) b g, hcomm x, mul_assoc dti,
                  f.prop dti _ hdti_up, hdti0, hχ_inv t]
                rfl
          _ = ∑ z : F, (χ t : ℂ) * f.val (weylSL F * unipSL z * g) :=
              Equiv.sum_comp e (fun z => (χ t : ℂ) * f.val (weylSL F * unipSL z * g))
      let T : IndSL χ →ₗ[ℂ] IndSL χ :=
        { toFun := fun f => ⟨fun g => ∑ x : F, f.val (weylSL F * unipSL x * g), hT_mem f⟩
          map_add' := fun _ _ => by ext g; simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ => by ext g; simp [Finset.mul_sum] }
      have hT_equiv (h : SL2 F) (f : IndSL χ) : T (sl_rLin χ h f) = sl_rLin χ h (T f) := by
        ext g
        change ∑ x : F, f.val (weylSL F * unipSL x * g * h) =
          ∑ x : F, f.val (weylSL F * unipSL x * (g * h))
        exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc]
      have hsum_chi0 : ∑ y ∈ Finset.univ.erase (0 : F),
          (if h : y ≠ 0 then (χ (Units.mk0 y h)⁻¹ : ℂ) else 0) = 0 := by
        have hex : ∃ a : Fˣ, (χ a : ℂ) ≠ 1 := by
          by_contra hall; push Not at hall; exact hχ1 (by ext a; exact hall a)
        obtain ⟨a, ha⟩ := hex
        set S : ℂ := ∑ y ∈ Finset.univ.erase (0 : F),
          (if h : y ≠ 0 then (χ (Units.mk0 y h)⁻¹ : ℂ) else 0)
        have hmul : (χ a⁻¹ : ℂ) * S = S := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun y _ => (a : F) * y)
            (fun y hy => Finset.mem_erase.mpr ⟨mul_ne_zero a.ne_zero (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => mul_left_cancel₀ a.ne_zero h)
            (fun z hz => ⟨(a : F)⁻¹ * z,
              Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero a.ne_zero) (Finset.mem_erase.mp hz).1, Finset.mem_univ _⟩,
              by simp [a.ne_zero]⟩)
            (fun y hy => by
              have hyn : y ≠ 0 := (Finset.mem_erase.mp hy).1
              have hayn : (a : F) * y ≠ 0 := mul_ne_zero a.ne_zero hyn
              simp only [dif_pos hyn, dif_pos hayn]
              have hu : (Units.mk0 ((a : F) * y) hayn)⁻¹ = a⁻¹ * (Units.mk0 y hyn)⁻¹ :=
                Units.ext (by simp [mul_inv_rev, mul_comm])
              rw [hu, map_mul, Units.val_mul])
        have h0 : ((χ a⁻¹ : ℂ) - 1) * S = 0 := by linear_combination hmul
        rw [hχ_inv a] at h0
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)
      set lam : ℂ := (Fintype.card F : ℂ) * (χ (-1 : Fˣ) : ℂ)
      have hT2 : T.comp T = lam • LinearMap.id := by
        ext f g
        change ∑ x : F, ∑ y : F, f.val (weylSL F * unipSL y * (weylSL F * unipSL x * g)) =
          lam * f.val g
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
        have h0 : ∑ x : F, f.val (weylSL F * unipSL 0 * (weylSL F * unipSL x * g)) = lam * f.val g := by
          have hterm (x : F) : f.val (weylSL F * unipSL 0 * (weylSL F * unipSL x * g)) =
              (χ (-1 : Fˣ) : ℂ) * f.val g := by
            let m : SL2 F := ⟨!![-1, -x; 0, -1], by rw [Matrix.det_fin_two]; simp⟩
            have hm_up : IsUpperSL m := by simp [IsUpperSL, m]
            have hm0 : slDiag0 m hm_up = -1 := Units.ext (by simp [slDiag0, m])
            have heq : weylSL F * unipSL 0 * (weylSL F * unipSL x * g) = m * g := by
              rw [← mul_assoc]; congr 1; ext i j
              change ((weylSL F * unipSL 0).val * (weylSL F * unipSL x).val) i j = m.val i j
              rw [weyl_unip_val, weyl_unip_val]
              fin_cases i <;> fin_cases j <;> simp [m, Matrix.mul_apply, Fin.sum_univ_two]
            rw [heq, f.prop m g hm_up, hm0]
          rw [Finset.sum_congr rfl fun x _ => hterm x]
          simp [lam, mul_assoc]
        have hnz : ∑ y ∈ Finset.univ.erase (0 : F),
            ∑ x : F, f.val (weylSL F * unipSL y * (weylSL F * unipSL x * g)) = 0 := by
          have hterm (y : F) (hy : y ∈ Finset.univ.erase (0 : F)) :
              ∑ x : F, f.val (weylSL F * unipSL y * (weylSL F * unipSL x * g)) =
              (if h : y ≠ 0 then (χ (Units.mk0 y h)⁻¹ : ℂ) else 0) * (T f).val g := by
            have hyn : y ≠ 0 := (Finset.mem_erase.mp hy).1
            rw [dif_pos hyn]
            change ∑ x : F, f.val (weylSL F * unipSL y * (weylSL F * unipSL x * g)) =
              (χ (Units.mk0 y hyn)⁻¹ : ℂ) * ∑ z : F, f.val (weylSL F * unipSL z * g)
            rw [Finset.mul_sum]
            let m : SL2 F := ⟨!![y⁻¹, -1; 0, y], by rw [Matrix.det_fin_two]; simp [hyn]⟩
            have hm_up : IsUpperSL m := by simp [IsUpperSL, m]
            have hm0 : slDiag0 m hm_up = (Units.mk0 y hyn)⁻¹ := Units.ext (by simp [slDiag0, m])
            have heq (x : F) :
                weylSL F * unipSL y * (weylSL F * unipSL x * g) =
                m * (weylSL F * unipSL (x - y⁻¹) * g) := by
              rw [← mul_assoc (weylSL F * unipSL y), ← mul_assoc m]
              congr 1; ext i j
              change ((weylSL F * unipSL y).val * (weylSL F * unipSL x).val) i j =
                (m.val * (weylSL F * unipSL (x - y⁻¹)).val) i j
              rw [weyl_unip_val, weyl_unip_val, weyl_unip_val]
              fin_cases i <;> fin_cases j <;> simp [m, Matrix.mul_apply, Fin.sum_univ_two]
              · field_simp [hyn]; ring
              · field_simp [hyn]; ring
            refine (Finset.sum_congr rfl fun x _ => by rw [heq x, f.prop m _ hm_up, hm0]).trans ?_
            exact Equiv.sum_comp (Equiv.subRight y⁻¹)
              (fun z => (χ (Units.mk0 y hyn)⁻¹ : ℂ) * f.val (weylSL F * unipSL z * g))
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_chi0, zero_mul]
        rw [h0, hnz, add_zero]
      have hlam_ne : lam ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (χ (-1 : Fˣ)).ne_zero
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self lam
      have hc_ne : c ≠ 0 := fun h0 => hlam_ne (by rw [hc, h0, mul_zero])
      have hTf0 : (T f0).val 1 = 0 := by
        change ∑ x : F, f0.val (weylSL F * unipSL x * 1) = 0
        exact Finset.sum_eq_zero fun x _ => by rw [mul_one, hf0w x]
      have hTp : T ≠ c • LinearMap.id := fun heq => by
        have h1 := congr_fun (congr_arg Subtype.val (LinearMap.congr_fun heq f0)) 1
        rw [hTf0] at h1; simp [hf01] at h1; exact hc_ne h1.symm
      have hTm : T ≠ -c • LinearMap.id := fun heq => by
        have h1 := congr_fun (congr_arg Subtype.val (LinearMap.congr_fun heq f0)) 1
        rw [hTf0] at h1; simp [hf01] at h1; exact hc_ne h1
      let Lc : IndSL χ →ₗ[ℂ] IndSL χ := T - c • LinearMap.id
      let W : Submodule ℂ (IndSL χ) := LinearMap.ker Lc
      refine ⟨W, ?_, ?_, ?_⟩
      · intro hb
        have hex : ∃ v : IndSL χ, T v + c • v ≠ 0 := by
          by_contra hall; push Not at hall
          apply hTm; ext v g
          have hv : T v = -(c • v) := eq_neg_of_add_eq_zero_left (hall v)
          simpa using congr_fun (congr_arg Subtype.val hv) g
        obtain ⟨v, hv⟩ := hex
        have hmem : T v + c • v ∈ W := by
          change Lc (T v + c • v) = 0
          have hTT := LinearMap.congr_fun hT2 v
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hTT
          simp only [Lc, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
            map_smul, hTT, hc, smul_sub, smul_smul]; abel
        rw [hb, Submodule.mem_bot] at hmem; exact hv hmem
      · intro ht; apply hTp; ext v g
        have hmem : Lc v = 0 := (ht.symm ▸ Submodule.mem_top : v ∈ W)
        exact congr_fun (congr_arg Subtype.val (sub_eq_zero.mp hmem)) g
      · intro h f hf
        change Lc (sl_rLin χ h f) = 0
        have hf' : T f - c • f = 0 := hf
        simp only [Lc, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        rw [hT_equiv, ← map_smul, ← map_sub, hf', map_zero]

end OMAMo464837Proof

theorem OMA.solution : type_of% @OMA.S_mo_464837.main :=
  ⟨fun _ _ g => OMAMo464837Proof.gl_bruhat g,
   fun _ _ g => OMAMo464837Proof.sl_bruhat g,
   fun _ _ χ₁ χ₂ => OMAMo464837Proof.res_equiv χ₁ χ₂,
   fun _ _ _ _ _ ρ χ A h1 h2 h3 h4 h5 h6 => OMAMo464837Proof.clifford_split ρ χ A h1 h2 h3 h4 h5 h6,
   fun _ _ hp => OMAMo464837Proof.padic_mod_squares_card hp,
   fun _ _ => OMAMo464837Proof.trivial_subrep,
   fun _ _ _ χ hc => OMAMo464837Proof.finite_field_iff χ hc⟩
