import OMAStatements.S_mo_251769
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_251769

variable {F : Type} [Field F]

lemma det_ne (g : GL (Fin 2) F) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma Ad_mul (g h : GL (Fin 2) F) : Ad (g * h) = Ad g * Ad h := by
  have e : (g * h).val = g.val * h.val := rfl
  unfold Ad
  rw [e, Matrix.det_mul, mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma Ad_one : Ad (1 : GL (Fin 2) F) = 1 := by
  unfold Ad
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def AdH : GL (Fin 2) F →* GL (Fin 3) F :=
  MonoidHom.toHomUnits (G := GL (Fin 2) F)
    { toFun := Ad, map_one' := Ad_one, map_mul' := Ad_mul }

lemma AdH_val (g : GL (Fin 2) F) : (AdH g).val = Ad g := rfl

def U (a : F) : GL (Fin 2) F :=
  ⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def L (a : F) : GL (Fin 2) F :=
  ⟨!![1, 0; a, 1], !![1, 0; -a, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

lemma Ad_U (a : F) : Ad (U a) = rootOp (adE F) (adE2 F) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ad, U, rootOp, adE, adE2, Matrix.one_apply, mul_comm]

lemma Ad_L (a : F) : Ad (L a) = rootOp (adF F) (adF2 F) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ad, L, rootOp, adF, adF2, Matrix.one_apply, mul_comm]

lemma U_mem (a : F) : U a ∈ steinbergStd F := Subgroup.subset_closure ⟨a, Or.inl rfl⟩
lemma L_mem (a : F) : L a ∈ steinbergStd F := Subgroup.subset_closure ⟨a, Or.inr rfl⟩

lemma std_aux (g : GL (Fin 2) F) (hg : g.val.det = 1) (hc : g.val 1 0 ≠ 0) :
    g ∈ steinbergStd F := by
  have : g = U ((g.val 0 0 - 1) / g.val 1 0) * L (g.val 1 0) * U ((g.val 1 1 - 1) / g.val 1 0) := by
    rw [Matrix.det_fin_two] at hg
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, L] <;> field_simp <;>
      first | ring1 | linear_combination hg | linear_combination -hg
  rw [this]
  exact mul_mem (mul_mem (U_mem _) (L_mem _)) (U_mem _)

lemma std_iff (g : GL (Fin 2) F) : g ∈ steinbergStd F ↔ g.val.det = 1 := by
  constructor
  · intro h
    have hle : steinbergStd F ≤ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)).ker := by
      refine (Subgroup.closure_le _).2 ?_
      rintro u ⟨a, h | h⟩ <;>
      · refine MonoidHom.mem_ker.2 (Units.ext ?_)
        change u.val.det = 1
        rw [h]; simp [Matrix.det_fin_two]
    exact congrArg Units.val (MonoidHom.mem_ker.1 (hle h))
  · intro hg
    by_cases hc : g.val 1 0 = 0
    · have h1 : g * L 1 ∈ steinbergStd F := by
        apply std_aux
        · change (g.val * (L 1).val).det = 1
          rw [Matrix.det_mul, hg]; simp [L, Matrix.det_fin_two]
        · rw [Matrix.det_fin_two, hc] at hg
          have : g.val 1 1 ≠ 0 := by
            intro h; rw [h] at hg; simp at hg
          simpa [L, Matrix.mul_apply, Fin.sum_univ_succ, hc] using this
      exact (Subgroup.mul_mem_cancel_right _ (L_mem 1)).1 h1
    · exact std_aux g hg hc

lemma ad_eq : steinbergAd F = (steinbergStd F).map AdH := by
  unfold steinbergAd steinbergStd
  rw [MonoidHom.map_closure]
  congr 1
  ext u
  constructor
  · rintro ⟨a, h | h⟩
    · exact ⟨U a, ⟨a, Or.inl rfl⟩, Units.ext (by rw [AdH_val, Ad_U, h])⟩
    · exact ⟨L a, ⟨a, Or.inr rfl⟩, Units.ext (by rw [AdH_val, Ad_L, h])⟩
  · rintro ⟨g, ⟨a, h | h⟩, rfl⟩
    · have : g = U a := Units.ext h
      exact ⟨a, Or.inl (by rw [this, AdH_val, Ad_U])⟩
    · have : g = L a := Units.ext h
      exact ⟨a, Or.inr (by rw [this, AdH_val, Ad_L])⟩

lemma ad_iff (u : GL (Fin 3) F) :
    u ∈ steinbergAd F ↔ ∃ g : GL (Fin 2) F, g.val.det = 1 ∧ u.val = Ad g := by
  rw [ad_eq, Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, (std_iff g).1 hg, rfl⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, (std_iff g).2 hg, Units.ext h.symm⟩

lemma sq_iff (u : GL (Fin 3) F) (g : GL (Fin 2) F) (hu : u.val = Ad g) :
    u ∈ steinbergAd F ↔ IsSquare g.val.det := by
  have hd := det_ne g
  rw [ad_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [hu] at h
    have h0 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 0) 2
    simp only [Ad, hk] at h0 h2
    simp at h0 h2
    by_cases ha : g.val 0 0 = 0
    · have hb : g.val 0 1 ≠ 0 := by
        intro hb; apply hd; rw [Matrix.det_fin_two, ha, hb]; ring
      have hk0 : k.val 0 1 ≠ 0 := by
        intro hk0; rw [hk0] at h2; simp [hb] at h2; exact hd (by simpa using h2)
      refine ⟨g.val 0 1 / k.val 0 1, ?_⟩
      field_simp at h2 ⊢
      linear_combination -h2
    · have hk0 : k.val 0 0 ≠ 0 := by
        intro hk0; rw [hk0] at h0; simp [ha] at h0; exact hd (by simpa using h0)
      refine ⟨g.val 0 0 / k.val 0 0, ?_⟩
      field_simp at h0 ⊢
      linear_combination -h0
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by rintro rfl; exact hd (by simpa using hr)
    have hdet : (r⁻¹ • g.val).det = 1 := by
      rw [Matrix.det_smul, hr]; simp; field_simp
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (r⁻¹ • g.val) (by rw [hdet]; exact one_ne_zero),
      hdet, ?_⟩
    rw [hu]
    have e : (Matrix.GeneralLinearGroup.mkOfDetNeZero (r⁻¹ • g.val)
      (by rw [hdet]; exact one_ne_zero)).val = r⁻¹ • g.val := rfl
    unfold Ad
    rw [e, hdet, hr]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp

def Nice (h : F → F) : Prop := ∃ (N : ℕ) (Q : Polynomial F), ∀ t ≠ 0, h t * t ^ N = Q.eval t

lemma nice_eval {σ : Type} (f : σ → F → F) (hf : ∀ i, Nice (f i)) (P : MvPolynomial σ F) :
    Nice (fun t => MvPolynomial.eval (fun i => f i t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨N, Q, h⟩ := hp
    obtain ⟨M, R, k⟩ := hq
    refine ⟨N + M, Q * Polynomial.X ^ M + R * Polynomial.X ^ N, fun t ht => ?_⟩
    have h1 := h t ht
    have k1 := k t ht
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      map_add, ← h1, ← k1]
    ring
  | mul_X p i hp =>
    obtain ⟨N, Q, h⟩ := hp
    obtain ⟨M, R, k⟩ := hf i
    refine ⟨N + M, Q * R, fun t ht => ?_⟩
    have h1 := h t ht
    have k1 := k t ht
    simp only [Polynomial.eval_mul, map_mul, MvPolynomial.eval_X, ← h1, ← k1]
    ring

def T (t : F) (ht : t ≠ 0) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![t, 0; 0, 1] (by simpa [Matrix.det_fin_two] using ht)

def D (t : F) : Matrix (Fin 3) (Fin 3) F := !![t, 0, 0; 0, 1, 0; 0, 0, t⁻¹]

lemma Ad_T (t : F) (ht : t ≠ 0) : Ad (T t ht) = D t := by
  have e : (T t ht).val = !![t, 0; 0, 1] := rfl
  unfold Ad
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.det_fin_two] <;> field_simp

lemma nice_entry (A : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    Nice (fun t : F => (A * D t) i j) := by
  fin_cases j
  · exact ⟨0, Polynomial.C (A i 0) * Polynomial.X, fun t ht => by
      simp [D, Matrix.mul_apply, Fin.sum_univ_succ]⟩
  · exact ⟨0, Polynomial.C (A i 1), fun t ht => by
      simp [D, Matrix.mul_apply, Fin.sum_univ_succ]⟩
  · exact ⟨1, Polynomial.C (A i 2), fun t ht => by
      simp [D, Matrix.mul_apply, Fin.sum_univ_succ, ht]⟩

lemma zariski [Infinite F] (g : GL (Fin 2) F) : InZariskiClosure (steinbergAd F) (Ad g) := by
  intro P hP
  have hd := det_ne g
  obtain ⟨N, Q, h⟩ := nice_eval (fun (ij : Fin 3 × Fin 3) (t : F) => (Ad g * D t) ij.1 ij.2)
    (fun ij => nice_entry _ _ _) P
  have key : ∀ s : F, s ≠ 0 → Q.eval (g.val.det * s ^ 2) = 0 := by
    intro s hs
    have ht : g.val.det * s ^ 2 ≠ 0 := mul_ne_zero hd (pow_ne_zero _ hs)
    rw [← h _ ht]
    have hm : AdH (g * T _ ht) ∈ steinbergAd F := by
      rw [sq_iff _ _ (AdH_val _)]
      refine ⟨g.val.det * s, ?_⟩
      change (g.val * !![g.val.det * s ^ 2, 0; 0, 1]).det = _
      rw [Matrix.det_mul, Matrix.det_fin_two_of]; ring
    have := hP _ hm
    rw [AdH_val, Ad_mul, Ad_T] at this
    simp only [this, zero_mul]
  have hc : Q.comp (Polynomial.C g.val.det * Polynomial.X ^ 2) = 0 := by
    have : Polynomial.X * Q.comp (Polynomial.C g.val.det * Polynomial.X ^ 2) = 0 := by
      apply Polynomial.funext
      intro s
      by_cases hs : s = 0
      · simp [hs]
      · simp [Polynomial.eval_comp, key s hs]
    exact (mul_eq_zero.1 this).resolve_left Polynomial.X_ne_zero
  have hQ : Q = 0 := by
    rcases Polynomial.comp_eq_zero_iff.1 hc with h | ⟨_, h⟩
    · exact h
    · exfalso
      have := congrArg (fun p => Polynomial.coeff p 2) h
      simp [Polynomial.coeff_C] at this
      exact hd (by simpa using this)
  have h1 := h 1 one_ne_zero
  have hD : D (1 : F) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  simpa [hQ, hD] using h1

lemma conj (g : GL (Fin 2) F) (v : Fin 3 → F) :
    toMat (Ad g *ᵥ v) = g.val * toMat v * (g⁻¹).val := by
  have hd := det_ne g
  have h : toMat (Ad g *ᵥ v) * g.val = g.val * toMat v := by
    have hd' := hd
    unfold Ad
    rw [Matrix.det_fin_two] at hd' ⊢
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      field_simp <;> ring
  rw [← h, mul_assoc, Units.mul_inv, mul_one]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_251769 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_251769.main := by
  refine ⟨fun F _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, conj, ad_iff, sq_iff, fun _ => zariski, std_iff⟩, ?_⟩
  · intro v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, adE, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · intro v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, adF, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adE, adE2, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adE, adE2, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adF, adF2, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adF, adF2, Matrix.mul_apply, Fin.sum_univ_succ]
  · refine ⟨AdH (T (-1) (by norm_num)), zariski _, ?_⟩
    rw [sq_iff _ _ (AdH_val _)]
    rintro ⟨r, hr⟩
    have e : (T (-1 : ℚ) (by norm_num)).val.det = -1 := by
      change (!![(-1 : ℚ), 0; 0, 1]).det = -1
      simp [Matrix.det_fin_two]
    rw [e] at hr
    nlinarith [mul_self_nonneg r]
