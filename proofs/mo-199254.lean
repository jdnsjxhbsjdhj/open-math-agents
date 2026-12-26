import OMAStatements.S_mo_199254

/-!
Source: https://mathoverflow.net/questions/199254
Credit: @Student, @Kay0k1

Proof of the mapping torus extension criterion and explicit genus-1 fibered
knot complement automorphisms (hyperelliptic involution, figure-eight, trefoil).

Scope caveat: Formalizes the algebraic mapping torus extension criterion and
its genus-1 matrix realizations. Does not formalize smooth 3-manifold topology.
-/

open OMA.S_mo_199254

private lemma perm_conj_zpow {X : Type*} (φ f : Equiv.Perm X) (ε : ℤ)
    (hconj : ∀ x : X, f (φ x) = (φ ^ ε) (f x)) (k : ℤ) (x : X) :
    f ((φ ^ k) x) = (φ ^ (ε * k)) (f x) := by
  have hfeq : f * φ * f⁻¹ = φ ^ ε := by
    ext y
    have := hconj (f⁻¹ y)
    simpa [Equiv.Perm.mul_apply] using this
  have hpow : (f * φ * f⁻¹) ^ k = φ ^ (ε * k) := by
    rw [hfeq, zpow_mul]
  have hconj_pow : f * (φ ^ k) * f⁻¹ = (f * φ * f⁻¹) ^ k := by
    have := map_zpow (MulAut.conj f) φ k
    simpa [MulAut.conj_apply] using this
  rw [hpow] at hconj_pow
  have := congr_arg (fun g : Equiv.Perm X => g (f x)) hconj_pow
  simpa [Equiv.Perm.mul_apply] using this

theorem OMA.solution : type_of% @OMA.S_mo_199254.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Equivalence relation
    intro X φ
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, t⟩
      simp [mtRel]
    · intro ⟨x, t⟩ ⟨y, s⟩ h
      simp only [mtRel] at h ⊢
      rw [h, show s - t = -(t - s) by omega, zpow_neg]
      exact (Equiv.Perm.inv_def (φ ^ (t - s))).symm ▸ (Equiv.symm_apply_apply (φ ^ (t - s)) x).symm
    · intro ⟨x, t⟩ ⟨y, s⟩ ⟨z, r⟩ hxy hyz
      simp only [mtRel] at hxy hyz ⊢
      rw [hyz, hxy, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      omega
  · -- Extension criterion
    intro X φ f ε _hε
    constructor
    · intro h x
      have hrel : mtRel φ (x, 1) (φ x, 0) := by
        simp [mtRel]
      have hl := h (x, 1) (φ x, 0) hrel
      simp only [mtRel, liftMap, mul_one, mul_zero, sub_zero] at hl
      exact hl
    · intro hconj ⟨x, t⟩ ⟨y, s⟩ hrel
      simp only [mtRel, liftMap] at hrel ⊢
      rw [hrel, perm_conj_zpow φ f ε hconj (t - s) x]
      congr 2
      ring
  · -- Hyperelliptic involution commutes with every 2x2 matrix
    intro A
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hyperInv, Matrix.mul_apply, Fin.sum_univ_two]
  · -- Figure-eight knot
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [fig8Mon, fig8Inv, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [fig8Conj, Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [fig8Conj, fig8Mon, fig8Inv, Matrix.mul_apply, Fin.sum_univ_two]
  · -- Trefoil knot
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [trefoilMon, trefoilInv, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [trefoilRefl, Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [trefoilRefl, trefoilMon, trefoilInv, Matrix.mul_apply, Fin.sum_univ_two]
