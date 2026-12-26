import OMAStatements.S_mo_217925
import Mathlib

namespace OMA.P_mo_217925

open OMA.S_mo_217925

lemma vandermonde_sub_linIndep {k n : ℕ} (σ : Finset (Fin k)) (hσ : σ.card ≤ n) :
    LinearIndependent ℝ (fun i : σ => fun j : Fin n => ((i.1.val : ℝ) ^ j.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hpoly : ∀ (q : Polynomial ℝ), q.natDegree < σ.card →
      (∑ i : σ, g i * q.eval (i.1.val : ℝ)) = 0 := fun q hq => by
    have hq_eq : ∀ x : ℝ, q.eval x = ∑ j : Fin n, q.coeff j.val * x ^ j.val := fun x => by
      rw [Polynomial.eval_eq_sum_range' (lt_of_lt_of_le hq hσ), ← Fin.sum_univ_eq_sum_range]
    calc ∑ i : σ, g i * q.eval (i.1.val : ℝ)
        = ∑ i : σ, g i * ∑ j : Fin n, q.coeff j.val * (i.1.val : ℝ) ^ j.val :=
            Finset.sum_congr rfl fun i _ => by rw [hq_eq]
      _ = ∑ j : Fin n, q.coeff j.val * ∑ i : σ, g i * (i.1.val : ℝ) ^ j.val := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hj := congrFun hg j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
            rw [hj, mul_zero]
  intro i0
  let L : Polynomial ℝ := ∏ r ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (r.1.val : ℝ))
  have hdeg : L.natDegree < σ.card := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase i0)
      (fun r : σ => Polynomial.X - Polynomial.C (r.1.val : ℝ))
    have h2 : ∑ r ∈ Finset.univ.erase i0,
        (Polynomial.X - Polynomial.C (r.1.val : ℝ)).natDegree = (Finset.univ.erase i0).card := by
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    have hdeg_le : L.natDegree ≤ (Finset.univ.erase i0).card := h1.trans (le_of_eq h2)
    have hcard : (Finset.univ.erase i0).card = σ.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_coe]
    have hpos : 0 < σ.card := Finset.card_pos.mpr ⟨i0.1, i0.2⟩
    omega
  have heval_eq : ∑ i : σ, g i * L.eval (i.1.val : ℝ) = g i0 * L.eval (i0.1.val : ℝ) := by
    refine Finset.sum_eq_single i0 (fun j _ hj => ?_) (by simp)
    have hzero : L.eval (j.1.val : ℝ) = 0 := by
      simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (sub_self _)
    rw [hzero, mul_zero]
  have hne : L.eval (i0.1.val : ℝ) ≠ 0 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
    have hri : r ≠ i0 := (Finset.mem_erase.mp hr).1
    intro hsub
    have hval : (i0.1.val : ℝ) = (r.1.val : ℝ) := sub_eq_zero.mp hsub
    have hnat : i0.1.val = r.1.val := by exact_mod_cast hval
    exact hri (Subtype.ext (Fin.ext hnat.symm))
  have h0 := hpoly L hdeg
  rw [heval_eq] at h0
  exact (mul_eq_zero.mp h0).resolve_right hne

end OMA.P_mo_217925

open OMA.P_mo_217925 OMA.S_mo_217925 in
theorem OMA.solution : type_of% @OMA.S_mo_217925.main := by
  intro k n K₁ K₂ v g c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsub w hw σ hσ; exact hw σ (hsub hσ)
  · ext w; simp only [simStiefel, Set.mem_ofPred_eq]
    constructor
    · intro hw i
      have hli := hw {i} (by simp)
      have hne := hli.ne_zero (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset (Fin k)))
      exact hne
    · intro hw σ hσ
      rw [Finset.card_eq_one] at hσ
      rcases hσ with ⟨i, rfl⟩
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      have hj : j = ⟨i, Finset.mem_singleton_self i⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
      rw [hj]
      rw [Finset.sum_eq_single ⟨i, Finset.mem_singleton_self i⟩
        (fun x _ hx => absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx)
        (fun h => absurd (Finset.mem_univ _) h)] at ha
      exact (smul_eq_zero.mp ha).resolve_right (hw i)
  · ext w; simp only [simStiefel, Set.mem_ofPred_eq, Set.mem_univ, forall_const]
    constructor
    · intro h
      have huniv := h Finset.univ
      let e : Fin k ≃ (Finset.univ : Finset (Fin k)) :=
        { toFun := fun i => ⟨i, Finset.mem_univ i⟩
          invFun := fun i => i.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact huniv.comp e e.injective
    · intro h σ
      exact h.comp Subtype.val Subtype.val_injective
  · constructor
    · rintro ⟨w, hw⟩
      have hli : LinearIndependent ℝ w := by
        have huniv := hw Finset.univ (Set.mem_univ _)
        exact huniv.comp (fun i : Fin k => ⟨i, Finset.mem_univ i⟩) (fun a b h => congrArg Subtype.val h)
      have hle := hli.fintype_card_le_finrank
      simpa using hle
    · intro hkn
      refine ⟨fun i j => (i.val : ℝ) ^ j.val, fun σ _ => ?_⟩
      exact vandermonde_sub_linIndep σ (le_trans (Finset.card_le_univ σ |>.trans (by simp)) hkn)
  · constructor
    · rintro ⟨w, hw⟩ σ hσ
      have hle := (hw σ hσ).fintype_card_le_finrank
      simpa using hle
    · intro hcard
      exact ⟨fun i j => (i.val : ℝ) ^ j.val, fun σ hσ => vandermonde_sub_linIndep σ (hcard σ hσ)⟩
  · intro hv σ hσ
    exact (hv σ hσ).map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)
  · intro hv hc σ hσ
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hsum : ∑ j : σ, (a j * c j.1) • v j.1 = 0 := by
      have : ∀ j : σ, (a j * c j.1) • v j.1 = a j • (c j.1 • v j.1) := fun j => mul_smul _ _ _
      simp_rw [this]; exact ha
    have h0 := (Fintype.linearIndependent_iff.mp (hv σ hσ)) (fun j => a j * c j.1) hsum i
    exact (mul_eq_zero.mp h0).resolve_right (hc i.1)
