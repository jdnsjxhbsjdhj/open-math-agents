import OMAStatements.S_mo_306259
import Mathlib

open Matrix OMA.S_mo_306259

namespace Aux306259

variable {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)

lemma inter_eq (i : Fin n) (x : Fin n → ℤ) : inter S (Pi.single i 1) x = (S *ᵥ x) i - (Sᵀ *ᵥ x) i := by
  simp only [inter, chi, single_dotProduct, one_mul]
  rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, Matrix.mulVec_transpose]

lemma dehn_apply (i : Fin n) (x : Fin n → ℤ) :
    dehn S i x = x + ((S *ᵥ x) i - (Sᵀ *ᵥ x) i) • Pi.single i 1 := by
  rw [← inter_eq]; rfl

lemma key (h : IsExceptional S) (x : Fin n → ℤ) : ∀ k ≤ n, ∃ y : Fin n → ℤ, (((List.ofFn (dehn S)).take k).reverse.prod) x = y ∧
    (∀ j : Fin n, k ≤ j → y j = x j) ∧ ∀ i : Fin n, (i : ℕ) < k → (Sᵀ *ᵥ y) i = (S *ᵥ x) i := by
  intro k
  induction k with
  | zero => intro _; exact ⟨x, by simp, fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨y, hy, h1, h2⟩ := ih (by omega)
    let m : Fin n := ⟨k, by omega⟩
    refine ⟨dehn S m y, ?_, ?_, ?_⟩
    · rw [List.take_succ_eq_append_getElem (by simpa using hk), List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.prod_cons, Module.End.mul_apply, hy, List.getElem_ofFn]
    · intro j hj
      have : j ≠ m := fun e => by rw [e] at hj; simp [m] at hj
      rw [dehn_apply]
      simp [this, h1 j (by omega)]
    · intro i hi
      have e1 : (Sᵀ *ᵥ dehn S m y) i = (Sᵀ *ᵥ y) i + ((S *ᵥ y) m - (Sᵀ *ᵥ y) m) * S m i := by
        rw [dehn_apply, mulVec_add, mulVec_smul]
        simp
      rw [e1]
      by_cases him : i = m
      · rw [him, h.1 m]
        have : (S *ᵥ y) m = (S *ᵥ x) m := by
          simp only [mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : k ≤ (j : ℕ)
          · rw [h1 j hj]
          · rw [h.2 m j (by simpa [m, Fin.lt_def] using hj)]; simp
        rw [← this]; ring
      · have hlt : i < m := by
          rw [Fin.lt_def]; have : (i : ℕ) ≠ k := fun e => him (Fin.ext e)
          show (i : ℕ) < k; omega
        rw [h.2 m i hlt, h2 i hlt]; ring

lemma transpose_monodromy (h : IsExceptional S) (x : Fin n → ℤ) : Sᵀ *ᵥ monodromy S x = S *ᵥ x := by
  obtain ⟨y, hy, -, h2⟩ := key S h x n le_rfl
  have : monodromy S x = y := by
    rw [← hy, monodromy, List.take_of_length_le (by simp)]
  rw [this]; funext i; exact h2 i i.2

lemma chi_left (x y : Fin n → ℤ) : chi S x y = (Sᵀ *ᵥ x) ⬝ᵥ y := by
  rw [chi, dotProduct_mulVec, mulVec_transpose]

lemma chi_monodromy (h : IsExceptional S) (x y : Fin n → ℤ) : chi S (monodromy S x) y = chi S y x := by
  rw [chi_left, transpose_monodromy S h, chi, dotProduct_comm]

lemma unique (h : IsExceptional S) (K : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (hK : ∀ x y, chi S (K x) y = chi S y x) :
    K = monodromy S := by
  refine LinearMap.ext fun x => ?_
  have h1 : Sᵀ *ᵥ (K x - monodromy S x) = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    refine dotProduct_eq _ _ fun y => ?_
    rw [← chi_left, ← chi_left, hK, chi_monodromy S h]
  have hdet : Sᵀ.det ≠ 0 := by
    rw [det_transpose, det_of_upperTriangular (fun i j hij => h.2 i j hij)]
    simp [h.1]
  exact sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hdet h1)

lemma exc_P2 : IsExceptional SP2 := by
  constructor
  · decide
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

lemma twist_apply (x : Fin 3 → ℤ) : twist x = ![x 2, x 0 - 3 * x 2, x 1 + 3 * x 2] := by
  funext i
  fin_cases i <;> simp [twist, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma chi_P2 (x y : Fin 3 → ℤ) : chi SP2 x y = x 0 * (y 0 + 3 * y 1 + 6 * y 2) + x 1 * (y 1 + 3 * y 2) + x 2 * y 2 := by
  simp [chi, SP2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma twist_isometry (x y : Fin 3 → ℤ) : chi SP2 (twist x) (twist y) = chi SP2 x y := by
  rw [chi_P2, chi_P2, twist_apply, twist_apply]
  simp; ring

lemma twist_cube : twist ^ 3 = monodromy SP2 := by
  refine unique SP2 exc_P2 _ fun x y => ?_
  rw [pow_succ, pow_two, Module.End.mul_apply, Module.End.mul_apply, chi_P2, chi_P2, twist_apply, twist_apply, twist_apply]
  simp; ring

noncomputable def twistInv : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) := Matrix.toLin' !![3, 1, 0; -3, 0, 1; 1, 0, 0]

lemma twistInv_apply (x : Fin 3 → ℤ) : twistInv x = ![3 * x 0 + x 1, -3 * x 0 + x 2, x 0] := by
  funext i
  fin_cases i <;> simp [twistInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

noncomputable def LU : (Module.End ℤ (Fin 3 → ℤ))ˣ where
  val := twist
  inv := twistInv
  val_inv := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, twist_apply, twistInv_apply]
    funext i; fin_cases i <;> simp
  inv_val := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, twistInv_apply, twist_apply]
    funext i; fin_cases i <;> simp

lemma inter_self (i : Fin n) (c : ℤ) : inter S (Pi.single i 1) (c • Pi.single i 1) = 0 := by
  simp only [inter, chi, mulVec_smul, smul_dotProduct, dotProduct_smul]; ring

lemma inter_add (i : Fin n) (x y : Fin n → ℤ) :
    inter S (Pi.single i 1) (x + y) = inter S (Pi.single i 1) x + inter S (Pi.single i 1) y := by
  simp only [inter, chi, mulVec_add, add_dotProduct, dotProduct_add]; ring

noncomputable def dehnInv (i : Fin n) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := (2 : ℤ) • LinearMap.id - dehn S i

lemma dehn_apply' (i : Fin n) (x : Fin n → ℤ) : dehn S i x = x + inter S (Pi.single i 1) x • Pi.single i 1 := rfl

lemma dehnInv_apply (i : Fin n) (x : Fin n → ℤ) : dehnInv S i x = x + (-inter S (Pi.single i 1) x) • Pi.single i 1 := by
  simp only [dehnInv, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, dehn_apply']
  module

noncomputable def TU (i : Fin n) : (Module.End ℤ (Fin n → ℤ))ˣ where
  val := dehn S i
  inv := dehnInv S i
  val_inv := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, dehnInv_apply, dehn_apply', inter_add, inter_self, Module.End.one_apply]
    module
  inv_val := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, dehn_apply', dehnInv_apply, inter_add, inter_self, Module.End.one_apply]
    module

/-- automorphisms congruent to 1 modulo 3 -/
def H3 : Subgroup (Module.End ℤ (Fin 3 → ℤ))ˣ where
  carrier := {u | ∀ x : Fin 3 → ℤ, ∃ w : Fin 3 → ℤ, (u : Module.End ℤ (Fin 3 → ℤ)) x = x + (3 : ℤ) • w}
  one_mem' := fun x => ⟨0, by simp⟩
  mul_mem' := by
    intro a b ha hb x
    obtain ⟨w, hw⟩ := hb x
    obtain ⟨w', hw'⟩ := ha (x + (3 : ℤ) • w)
    refine ⟨w + w', ?_⟩
    rw [Units.val_mul, Module.End.mul_apply, hw, hw']; module
  inv_mem' := by
    intro a ha x
    obtain ⟨w, hw⟩ := ha (((a⁻¹ : (Module.End ℤ (Fin 3 → ℤ))ˣ) : Module.End ℤ (Fin 3 → ℤ)) x)
    refine ⟨-w, ?_⟩
    rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply] at hw
    rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]; exact hw.symm

lemma T_mem (i : Fin 3) : TU SP2 i ∈ H3 := by
  intro x
  have : ∃ c : ℤ, inter SP2 (Pi.single i 1) x = 3 * c := by
    simp only [inter, chi_P2]
    fin_cases i
    · exact ⟨x 1 + 2 * x 2, by simp; ring⟩
    · exact ⟨x 2 - x 0, by simp; ring⟩
    · exact ⟨-2 * x 0 - x 1, by simp; ring⟩
  obtain ⟨c, hc⟩ := this
  refine ⟨c • Pi.single i 1, ?_⟩
  show dehn SP2 i x = _
  rw [dehn_apply', hc]; module

lemma closure_le : Subgroup.closure (Set.range (TU SP2)) ≤ H3 := by
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact T_mem i

lemma cube_mem : LU ^ 3 ∈ Subgroup.closure (Set.range (TU SP2)) := by
  have h : LU ^ 3 = TU SP2 2 * TU SP2 1 * TU SP2 0 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    show twist ^ 3 = dehn SP2 2 * dehn SP2 1 * dehn SP2 0
    rw [twist_cube, monodromy]
    simp [List.ofFn_succ, mul_assoc]
  rw [h]
  have := fun i => Subgroup.subset_closure (Set.mem_range_self (f := TU SP2) i)
  exact mul_mem (mul_mem (this 2) (this 1)) (this 0)

lemma main_iff (k : ℤ) (e : ℤˣ) :
    Units.map (algebraMap ℤ (Module.End ℤ (Fin 3 → ℤ))).toMonoidHom e * LU ^ k ∈ Subgroup.closure (Set.range (TU SP2)) ↔
      3 ∣ k ∧ e = 1 := by
  constructor
  · intro h
    have h1 := closure_le h
    have h2 : (LU ^ 3) ^ (k / 3) ∈ H3 := zpow_mem (closure_le cube_mem) _
    have hk : k = k % 3 + 3 * (k / 3) := by omega
    have h3 : LU ^ k = LU ^ (k % 3) * (LU ^ 3) ^ (k / 3) := by
      conv_lhs => rw [hk]
      rw [_root_.zpow_add, _root_.zpow_mul]; rfl
    rw [h3, ← mul_assoc, Subgroup.mul_mem_cancel_right _ h2] at h1
    obtain ⟨w, hw⟩ := h1 (Pi.single 0 1)
    have hw0 := congrFun hw 0
    have h5 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases h5 with h5 | h5 | h5
    · refine ⟨by omega, ?_⟩
      rw [h5] at hw0
      rcases Int.units_eq_one_or e with rfl | rfl
      · rfl
      · simp at hw0; omega
    · exfalso
      rw [h5] at hw0
      have : ((LU ^ (1 : ℤ) : (Module.End ℤ (Fin 3 → ℤ))ˣ) : Module.End ℤ (Fin 3 → ℤ)) = twist := by rw [zpow_one]; rfl
      rw [Units.val_mul, Module.End.mul_apply, this, twist_apply] at hw0
      simp at hw0; omega
    · exfalso
      rw [h5] at hw0
      have : ((LU ^ (2 : ℤ) : (Module.End ℤ (Fin 3 → ℤ))ˣ) : Module.End ℤ (Fin 3 → ℤ)) = twist * twist := by
        rw [zpow_two]; rfl
      rw [Units.val_mul, Module.End.mul_apply, this, Module.End.mul_apply, twist_apply, twist_apply] at hw0
      simp at hw0; omega
  · rintro ⟨⟨m, rfl⟩, rfl⟩
    rw [map_one, one_mul, _root_.zpow_mul]
    exact zpow_mem cube_mem m

end Aux306259

theorem OMA.solution : type_of% @OMA.S_mo_306259.main :=
  ⟨fun _ S h => ⟨Aux306259.chi_monodromy S h, Aux306259.unique S h⟩, Aux306259.twist_isometry, Aux306259.twist_cube,
    Aux306259.LU, Aux306259.TU SP2, rfl, fun _ => rfl, Aux306259.main_iff⟩
