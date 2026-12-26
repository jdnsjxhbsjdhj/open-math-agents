import OMAStatements.S_mo_323235
import Mathlib

namespace OMA_Helpers

lemma sum_split {k : Type*} [Field k] (m : ℕ) (x : Fin (2 * m) → k) :
    ∑ r, x r ^ 2 = ∑ j : Fin m, (x (finProdFinEquiv ((0 : Fin 2), j)) ^ 2
      + x (finProdFinEquiv ((1 : Fin 2), j)) ^ 2) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := m)), Fintype.sum_prod_type,
    Fin.sum_univ_two, Finset.sum_add_distrib]

/-- The linear change of variables. -/
def back {k : Type*} [Field k] (i : k) (m : ℕ) (u v : Fin m → k) (r : Fin (2 * m)) : k :=
  if ((finProdFinEquiv (m := 2) (n := m)).symm r).1 = 0 then
    (u (finProdFinEquiv.symm r).2 + v (finProdFinEquiv.symm r).2) / 2
  else (u (finProdFinEquiv.symm r).2 - v (finProdFinEquiv.symm r).2) / (2 * i)

lemma back_zero {k : Type*} [Field k] (i : k) (m : ℕ) (u v : Fin m → k) (j : Fin m) :
    back i m u v (finProdFinEquiv ((0 : Fin 2), j)) = (u j + v j) / 2 := by
  unfold back
  rw [Equiv.symm_apply_apply]
  simp

lemma back_one {k : Type*} [Field k] (i : k) (m : ℕ) (u v : Fin m → k) (j : Fin m) :
    back i m u v (finProdFinEquiv ((1 : Fin 2), j)) = (u j - v j) / (2 * i) := by
  unfold back
  rw [Equiv.symm_apply_apply]
  simp

lemma split_equiv {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (i : k) (hi : i ^ 2 = -1) (m : ℕ) :
    Nonempty (OMA.S_mo_323235.SpherePts k m ≃ OMA.S_mo_323235.SplitQuadricPts k m) := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  refine ⟨⟨fun x => ⟨(fun j => x.1 (finProdFinEquiv ((0 : Fin 2), j))
      + i * x.1 (finProdFinEquiv ((1 : Fin 2), j)),
      fun j => x.1 (finProdFinEquiv ((0 : Fin 2), j))
      - i * x.1 (finProdFinEquiv ((1 : Fin 2), j))), ?_⟩,
    fun p => ⟨back i m p.1.1 p.1.2, ?_⟩, ?_, ?_⟩⟩
  · refine Eq.trans ?_ ((sum_split m x.1).symm.trans x.2)
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (-(x.1 (finProdFinEquiv ((1 : Fin 2), j))) ^ 2) * hi
  · refine (sum_split m _).trans (Eq.trans ?_ p.2)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [back_zero, back_one, div_pow, div_pow, mul_pow, hi]
    field_simp
    ring
  · intro x
    apply Subtype.ext
    funext r
    obtain ⟨⟨a, j⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := m)).surjective r
    fin_cases a
    · refine (back_zero i m _ _ j).trans ?_
      field_simp
      simp
      try ring
    · refine (back_one i m _ _ j).trans ?_
      field_simp
      simp
      try ring
  · intro p
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext j
      simp only [back_zero, back_one]
      field_simp
      ring
    · funext j
      simp only [back_zero, back_one]
      field_simp
      ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_323235.main := by
  have h4 : Fintype.card (OMA.S_mo_323235.SpherePts (ZMod 3) 1) = 4 := by decide +kernel
  have h5 : Fintype.card (OMA.S_mo_323235.SplitQuadricPts (ZMod 3) 1) = 2 := by decide +kernel
  refine ⟨fun h2 i hi m => OMA_Helpers.split_equiv h2 i hi m, ?_, h4, h5, ?_⟩
  · intro k _ m
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have h := p.2
      simp [hp] at h
    · intro u hu
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
      refine ⟨Pi.single j (u j)⁻¹, ?_⟩
      have hj' : u j ≠ 0 := hj
      simp [Pi.single_apply, hj']
    · intro u v₁ v₂ t h₁ h₂
      have : ∑ j : Fin m, u j * ((1 - t) * v₁ j + t * v₂ j)
          = (1 - t) * ∑ j : Fin m, u j * v₁ j + t * ∑ j : Fin m, u j * v₂ j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, h₁, h₂]
      ring
  · refine ⟨fun e => ?_⟩
    have h := Fintype.card_congr e
    rw [h4, h5] at h
    omega
