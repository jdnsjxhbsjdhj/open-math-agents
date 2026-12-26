import OMAStatements.S_mo_58914
import Mathlib

namespace OMA_Helpers
open Module End

lemma kramers {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : W → W) (hadd : ∀ v w, T (v + w) = T v + T w)
    (hsm : ∀ (a : ℂ) v, T (a • v) = (starRingEnd ℂ a) • T v)
    (hT : ∀ v, T (T v) = -v) : Even (finrank ℂ W) := by
  let L : W →ₛₗ[starRingEnd ℂ] W := { toFun := T, map_add' := hadd, map_smul' := hsm }
  have hL : ∀ v, L (L v) = -v := hT
  let b := finBasis ℂ W
  let A : Matrix (Fin (finrank ℂ W)) (Fin (finrank ℂ W)) ℂ := fun i j => b.repr (L (b j)) i
  have hA : A * A.map (starRingEnd ℂ) = -1 := by
    ext k j
    have h1 : L (b j) = ∑ i, A i j • b i := (b.sum_repr (L (b j))).symm
    have h2 : L (L (b j)) = ∑ i, (starRingEnd ℂ (A i j)) • L (b i) := by
      conv_lhs => rw [h1]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => L.map_smulₛₗ _ _
    rw [hL] at h2
    have h3 := congrArg (fun v => b.repr v k) h2
    simp only [map_neg, map_sum, map_smul, Finsupp.neg_apply, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self] at h3
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    rw [Finsupp.single_apply] at h3
    simp only [eq_comm (a := k)]
    rw [h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hd := congrArg Matrix.det hA
  have hm : (A.map (starRingEnd ℂ)).det = starRingEnd ℂ A.det :=
    ((starRingEnd ℂ).map_det A).symm
  rw [Matrix.det_mul, hm, Complex.mul_conj, Matrix.det_neg, Matrix.det_one, mul_one,
    Fintype.card_fin] at hd
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hd
  have h4 : Complex.normSq A.det = -1 := by exact_mod_cast hd
  linarith [Complex.normSq_nonneg A.det]

lemma two_tors : {k : UnitAddCircle | -k = k} = {0, ((1 / 2 : ℝ) : UnitAddCircle)} := by
  ext k
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective k
  change -(x : UnitAddCircle) = (x : UnitAddCircle) ↔
    (x : UnitAddCircle) = 0 ∨ (x : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)
  rw [neg_eq_iff_add_eq_zero, ← sub_eq_zero (b := ((1 / 2 : ℝ) : UnitAddCircle)),
    ← AddCircle.coe_add, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff,
    AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨n, hn⟩
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · left; refine ⟨m, ?_⟩; push_cast at hn; linarith
    · right; refine ⟨m, ?_⟩; push_cast at hn; linarith
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · refine ⟨2 * m, ?_⟩; push_cast; linarith
    · refine ⟨2 * m + 1, ?_⟩; push_cast; linarith

lemma half_ne : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h.symm
  have h2 : (2 * n : ℝ) = 1 := by
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

end OMA_Helpers

open Module End in
theorem OMA.solution : type_of% @OMA.S_mo_58914.main := by
  refine ⟨fun p q c => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_58914.dirac, Matrix.conjTranspose_apply, sub_eq_add_neg]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_58914.dirac, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · intro E
    simp [OMA.S_mo_58914.dirac, Matrix.det_fin_two]
    ring_nf
    simp [Complex.I_sq]
    ring
  · intro G V _ _ _ _ H Θ hΘ hH
    have key : ∀ (k : G) (E : ℝ) (v : V), v ∈ eigenspace (H k) (E : ℂ) →
        Θ v ∈ eigenspace (H (-k)) (E : ℂ) := by
      intro k E v hv
      rw [mem_eigenspace_iff] at hv ⊢
      rw [← hH, hv, Θ.map_smulₛₗ, Complex.conj_ofReal]
    constructor
    · intro k E
      let j : eigenspace (H k) (E : ℂ) ≃+ eigenspace (H (-k)) (E : ℂ) :=
        { toFun := fun v => ⟨Θ v, key k E v v.2⟩
          invFun := fun v => ⟨-Θ v, neg_mem (by simpa using key (-k) E v v.2)⟩
          left_inv := fun v => Subtype.ext (by simp [hΘ])
          right_inv := fun v => Subtype.ext (by simp [hΘ])
          map_add' := fun v w => Subtype.ext (by simp) }
      have hb : Function.Bijective (starRingEnd ℂ) := (star_involutive (R := ℂ)).bijective
      have := rank_eq_of_equiv_equiv (starRingEnd ℂ) j hb
        (fun r m => Subtype.ext (by simp [j]))
      exact congrArg Cardinal.toNat this
    · intro k hk E
      refine OMA_Helpers.kramers (fun v : eigenspace (H k) (E : ℂ) =>
        (⟨Θ v, by simpa only [hk] using key k E v v.2⟩ : eigenspace (H k) (E : ℂ))) ?_ ?_ ?_
      · intro v w; exact Subtype.ext (by simp)
      · intro a v; exact Subtype.ext (by simp)
      · intro v; exact Subtype.ext (by simp [hΘ])
  · have : {k : UnitAddCircle × UnitAddCircle | -k = k} =
        {k : UnitAddCircle | -k = k} ×ˢ {k : UnitAddCircle | -k = k} := by
      ext ⟨a, b⟩
      simp [Prod.ext_iff]
    rw [this, Set.ncard_prod, OMA_Helpers.two_tors, Set.ncard_pair OMA_Helpers.half_ne]
