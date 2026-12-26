import OMAStatements.S_mo_293870
import Mathlib
open OMA.S_mo_293870 MvPolynomial
namespace OMA_Helpers
noncomputable section
variable {k : Type} [Field k] {d : ℕ}

def lin : MvPolynomial (Fin d) k →ₗ[k] (Fin d → k) :=
  LinearMap.pi fun i => (aeval (R := k) (0 : Fin d → k)).toLinearMap ∘ₗ (pderiv i).toLinearMap

lemma lin_apply (p : MvPolynomial (Fin d) k) (i : Fin d) :
    lin p i = aeval (0 : Fin d → k) (pderiv i p) := rfl

def L : (Fin d → k) →ₗ[k] MvPolynomial (Fin d) k where
  toFun := linForm k d
  map_add' a b := by simp [linForm, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [linForm, Finset.smul_sum, mul_smul]

lemma L_apply (c : Fin d → k) : L c = linForm k d c := rfl

lemma X_mem (i : Fin d) : (X i : MvPolynomial (Fin d) k) ∈ originIdeal k d :=
  Ideal.subset_span ⟨i, rfl⟩

lemma L_mem (c : Fin d → k) : L c ∈ originIdeal k d := by
  rw [L_apply, linForm]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (X_mem i)

lemma aeval_L (c : Fin d → k) : aeval (0 : Fin d → k) (L c) = 0 := by
  simp [L_apply, linForm]

lemma cc_L (c : Fin d → k) : constantCoeff (L c) = 0 := by
  simp [L_apply, linForm]

lemma lin_X (j : Fin d) : lin (X j : MvPolynomial (Fin d) k) = Pi.single j 1 := by
  funext i
  rw [lin_apply, pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_apply, h, Ne.symm h, eq_comm]

lemma lin_L (c : Fin d → k) : lin (L c) = c := by
  rw [L_apply, linForm, map_sum]
  simp only [map_smul, lin_X]
  funext i
  simp [Pi.single_apply]

lemma lin_mul (p q : MvPolynomial (Fin d) k) :
    lin (p * q) = aeval (0 : Fin d → k) p • lin q + aeval (0 : Fin d → k) q • lin p := by
  funext i
  simp [lin_apply, Derivation.leibniz]

lemma L_single (j : Fin d) (a : k) : L (a • Pi.single j 1) = C a * (X j : MvPolynomial (Fin d) k) := by
  rw [map_smul, L_apply, linForm, smul_eq_C_mul]
  congr 1
  simp [Pi.single_apply]

lemma sub_mem_of (p : MvPolynomial (Fin d) k)
    (h : p - C (aeval (0 : Fin d → k) p) - L (lin p) ∈ originIdeal k d ^ 2) :
    p - C (aeval (0 : Fin d → k) p) ∈ originIdeal k d := by
  have := Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero h) (L_mem (lin p))
  simpa using this

lemma taylor (p : MvPolynomial (Fin d) k) :
    p - C (aeval (0 : Fin d → k) p) - L (lin p) ∈ originIdeal k d ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : lin (C a : MvPolynomial (Fin d) k) = 0 := by funext i; simp [lin_apply]
    simp [this]
  | add p q hp hq =>
    convert Ideal.add_mem _ hp hq using 1
    simp only [map_add]; ring
  | mul_X p j hp =>
    have h := Ideal.mul_mem_mul (sub_mem_of p hp) (X_mem (k := k) j)
    rw [← pow_two] at h
    convert h using 1
    rw [lin_mul, lin_X]
    simp only [map_mul, aeval_X, Pi.zero_apply, zero_smul, add_zero, L_single, mul_zero, map_zero]
    ring

def J (W : Submodule k (Fin d → k)) : Ideal (MvPolynomial (Fin d) k) where
  carrier := {p | aeval (0 : Fin d → k) p = 0 ∧ lin p ∈ W}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [map_add, h1, h3, add_zero], by rw [map_add]; exact W.add_mem h2 h4⟩
  smul_mem' := by
    rintro r p ⟨h1, h2⟩
    refine ⟨by rw [smul_eq_mul, map_mul, h1, mul_zero], ?_⟩
    rw [smul_eq_mul, lin_mul, h1, zero_smul, add_zero]
    exact W.smul_mem _ h2

lemma mem_J (W : Submodule k (Fin d → k)) (p : MvPolynomial (Fin d) k) :
    p ∈ J W ↔ aeval (0 : Fin d → k) p = 0 ∧ lin p ∈ W := Iff.rfl

lemma origin_zero {p : MvPolynomial (Fin d) k} (h : p ∈ originIdeal k d) :
    aeval (0 : Fin d → k) p = 0 := by
  have : originIdeal k d ≤ RingHom.ker (aeval (R := k) (0 : Fin d → k)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  exact this h

lemma mem_origin {p : MvPolynomial (Fin d) k} (h : aeval (0 : Fin d → k) p = 0) :
    p ∈ originIdeal k d := by
  simpa [h] using sub_mem_of p (taylor p)

lemma fat_eq (W : Submodule k (Fin d → k)) : fatIdeal k d W = J W := by
  apply le_antisymm
  · refine sup_le (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨aeval_L c, by rw [← L_apply, lin_L]; exact hc⟩
    · rw [pow_two, Ideal.mul_le]
      intro r hr s hs
      rw [mem_J, map_mul, lin_mul, origin_zero hr, origin_zero hs]
      simp
  · rintro p ⟨h1, h2⟩
    have h := taylor p
    rw [h1, map_zero, sub_zero] at h
    have h3 : L (lin p) ∈ fatIdeal k d W :=
      Ideal.mem_sup_left (Ideal.subset_span ⟨_, h2, rfl⟩)
    have h4 := Ideal.add_mem (fatIdeal k d W) (Ideal.mem_sup_right h) h3
    rwa [sub_add_cancel] at h4

def phi (W : Submodule k (Fin d → k)) :
    MvPolynomial (Fin d) k →ₗ[k] k × ((Fin d → k) ⧸ W) :=
  (aeval (R := k) (0 : Fin d → k)).toLinearMap.prod (W.mkQ ∘ₗ lin)

lemma phi_surj (W : Submodule k (Fin d → k)) : Function.Surjective (phi W) := by
  rintro ⟨a, b⟩
  obtain ⟨c, rfl⟩ := W.mkQ_surjective b
  refine ⟨C a + L c, ?_⟩
  have : lin (C a : MvPolynomial (Fin d) k) = 0 := by funext i; simp [lin_apply]
  simp [phi, cc_L, lin_L, this]

lemma phi_ker (W : Submodule k (Fin d → k)) :
    LinearMap.ker (phi W) = (fatIdeal k d W).restrictScalars k := by
  ext p
  rw [fat_eq, Submodule.restrictScalars_mem, mem_J]
  simp [phi]

lemma finrank_fat (W : Submodule k (Fin d → k)) :
    Module.finrank k (MvPolynomial (Fin d) k ⧸ fatIdeal k d W) + Module.finrank k W = d + 1 := by
  have e := ((Submodule.quotEquivOfEq _ _ (phi_ker W).symm).trans
    ((phi W).quotKerEquivOfSurjective (phi_surj W))).finrank_eq
  have e' : Module.finrank k (MvPolynomial (Fin d) k ⧸ fatIdeal k d W) =
    Module.finrank k (k × ((Fin d → k) ⧸ W)) := e
  have h := W.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at h
  rw [e', Module.finrank_prod, Module.finrank_self]
  omega

lemma sq_le (I : Ideal (MvPolynomial (Fin d) k))
    (h : Module.finrank k (MvPolynomial (Fin d) k ⧸ I) = 3)
    (h' : 3 ≤ Module.finrank k (MvPolynomial (Fin d) k ⧸ (I ⊔ originIdeal k d ^ 2))) :
    originIdeal k d ^ 2 ≤ I := by
  have : Module.Finite k (MvPolynomial (Fin d) k ⧸ I) :=
    Module.finite_of_finrank_pos (by omega)
  have : Module.Finite k (MvPolynomial (Fin d) k ⧸ (I ⊔ originIdeal k d ^ 2)) :=
    Module.finite_of_finrank_pos (by omega)
  let f := (Ideal.Quotient.factorₐ k (le_sup_left : I ≤ I ⊔ originIdeal k d ^ 2)).toLinearMap
  have hs : Function.Surjective f := Ideal.Quotient.factor_surjective le_sup_left
  have hf := LinearMap.finrank_le_finrank_of_surjective hs
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mpr hs
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hp)

lemma le_origin (I : Ideal (MvPolynomial (Fin d) k)) (hI : I ≠ ⊤)
    (h : originIdeal k d ^ 2 ≤ I) {p : MvPolynomial (Fin d) k} (hp : p ∈ I) :
    aeval (0 : Fin d → k) p = 0 := by
  by_contra h0
  apply hI
  set a := aeval (0 : Fin d → k) p
  have hq : (p - C a) ^ 2 ∈ I := h (Ideal.pow_mem_pow (sub_mem_of p (taylor p)) 2)
  have hc : C (a ^ 2) ∈ I := by
    have := Ideal.sub_mem _ hq (Ideal.mul_mem_right (p - 2 * C a) _ hp)
    convert this using 1
    rw [C_pow]; ring
  exact Ideal.eq_top_of_isUnit_mem _ hc ((isUnit_iff_ne_zero.mpr (pow_ne_zero 2 h0)).map C)

end
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_293870.main := by
  intro k _ d
  refine ⟨fun W hW => ?_, fun W W' h => ?_, fun I h h' => ?_⟩
  · have h1 : originIdeal k d ^ 2 ≤ fatIdeal k d W := le_sup_right
    have h2 := finrank_fat W
    refine ⟨h1, ?_, by omega, ?_⟩
    · rw [fat_eq]
      exact fun p hp => mem_origin hp.1
    · rw [sup_eq_left.mpr h1]; omega
  · rw [fat_eq, fat_eq] at h
    ext c
    have := congrArg (fun K => L c ∈ K) h
    simpa [mem_J, cc_L, lin_L] using this
  · have hs := sq_le I h h'
    have hI : I ≠ ⊤ := by
      rintro rfl
      have : Subsingleton (MvPolynomial (Fin d) k ⧸ (⊤ : Ideal (MvPolynomial (Fin d) k))) :=
        Ideal.Quotient.subsingleton_iff.mpr rfl
      rw [Module.finrank_zero_of_subsingleton] at h
      omega
    let W : Submodule k (Fin d → k) := (I.restrictScalars k).comap L
    have e : I = fatIdeal k d W := by
      apply le_antisymm
      · intro p hp
        have h0 := le_origin I hI hs hp
        rw [fat_eq]
        refine ⟨h0, ?_⟩
        have ht := hs (taylor p)
        rw [h0, map_zero, sub_zero] at ht
        have := Ideal.sub_mem _ hp ht
        rw [sub_sub_cancel] at this
        exact this
      · refine sup_le (Ideal.span_le.mpr ?_) hs
        rintro _ ⟨c, hc, rfl⟩
        exact hc
    refine ⟨W, ?_, e⟩
    have := finrank_fat W
    rw [← e] at this
    omega
