import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# The fixed field of the automorphisms of `ℂ` is `ℚ`

An automorphism of a polynomial ring on a transcendence basis extends to `ℂ` through
`IsAlgClosure.equivOfEquiv`. A transcendental `z` is put in a basis over `ℚ` and shifted by `1`; an
irrational algebraic `z` is sent to another root of its minimal polynomial by a Galois
automorphism of the algebraic closure of `ℚ` in `ℂ`, extended along a basis over it.
-/

/-- An automorphism of a polynomial ring over a transcendence basis of `ℂ` extends to `ℂ`. -/
private lemma extend_aut {K : Type*} [Field K] [Algebra K ℂ] {ι : Type*} {v : ι → ℂ}
    (hv : IsTranscendenceBasis K v) (φ : MvPolynomial ι K ≃+* MvPolynomial ι K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ p, σ (MvPolynomial.aeval v p) = MvPolynomial.aeval v (φ p) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let E := hv.1.aevalEquiv
  let e : Algebra.adjoin K (Set.range v) ≃+* Algebra.adjoin K (Set.range v) :=
    E.symm.toRingEquiv.trans (φ.trans E.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun p => ?_⟩
  have h (q : MvPolynomial ι K) :
      MvPolynomial.aeval v q = algebraMap (Algebra.adjoin K (Set.range v)) ℂ (E q) := by
    simp [E, AlgebraicIndependent.aevalEquiv]
  rw [h, h, IsAlgClosure.equivOfEquiv_algebraMap]
  congr 2
  simp [e]

private theorem fixed_rat : ∀ z : ℂ, (∀ σ : ℂ ≃+* ℂ, σ z = z) → ∃ q : ℚ, z = q := by
  intro z hz
  by_contra hq0
  have hq : ∀ q : ℚ, z ≠ q := fun q h => hq0 ⟨q, h⟩
  by_cases ha : IsAlgebraic ℚ z
  · -- algebraic case
    let A := algebraicClosure ℚ ℂ
    let a : A := ⟨z, mem_algebraicClosure_iff'.mpr ha.isIntegral⟩
    have hAa : IsAlgebraic ℚ a := (isAlgebraic_algebraMap_iff (algebraMap A ℂ).injective).mp ha
    let : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)
    have : Normal ℚ A := IsAlgClosure.normal ℚ A
    have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
    obtain ⟨y, hy, hya⟩ : ∃ y : A, Polynomial.aeval y (minpoly ℚ a) = 0 ∧ y ≠ a := by
      classical
      have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible hAa.isIntegral).separable
      have hcard := Polynomial.card_rootSet_eq_natDegree (K := A) hsep (IsAlgClosed.splits _)
      have hne : (minpoly ℚ a).natDegree ≠ 1 := by
        intro h
        rw [minpoly.natDegree_eq_one_iff] at h
        obtain ⟨q, hq'⟩ := h
        exact hq q (by rw [show z = (a : ℂ) from rfl, ← hq']; rfl)
      have hpos := minpoly.natDegree_pos hAa.isIntegral
      have ha_mem : a ∈ (minpoly ℚ a).rootSet A := by
        rw [Polynomial.mem_rootSet]
        exact ⟨minpoly.ne_zero hAa.isIntegral, minpoly.aeval ℚ a⟩
      obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcard]; omega) (⟨a, ha_mem⟩ : (minpoly ℚ a).rootSet A)
      refine ⟨y, ((Polynomial.mem_rootSet.mp y.2).2), fun h => hy (Subtype.ext h)⟩
    obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' hAa hy
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A ℂ
    obtain ⟨σ, hσ⟩ := extend_aut hs (MvPolynomial.mapEquiv _ τ.toRingEquiv)
    have h1 := hσ (MvPolynomial.C a)
    simp only [MvPolynomial.aeval_C, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C] at h1
    have h2 : σ z = (y : ℂ) := by
      change σ (algebraMap A ℂ a) = _
      rw [h1]
      simp [hτ]
    exact hya (Subtype.ext (h2.symm.trans (hz σ)))
  · -- transcendental case
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ)
      (algebraicIndependent_unique_type_iff.mpr ha : AlgebraicIndepOn ℚ id {z})
    let i0 : t := ⟨z, hzt rfl⟩
    let φf : MvPolynomial t ℚ →ₐ[ℚ] MvPolynomial t ℚ := MvPolynomial.aeval
      (fun i : t => if i = i0 then MvPolynomial.X i + 1 else MvPolynomial.X i)
    let ψf : MvPolynomial t ℚ →ₐ[ℚ] MvPolynomial t ℚ := MvPolynomial.aeval
      (fun i : t => if i = i0 then MvPolynomial.X i - 1 else MvPolynomial.X i)
    let φ : MvPolynomial t ℚ ≃+* MvPolynomial t ℚ :=
      (AlgEquiv.ofAlgHom φf ψf (by ext i; by_cases h : i = i0 <;> simp [φf, ψf, h])
        (by ext i; by_cases h : i = i0 <;> simp [φf, ψf, h])).toRingEquiv
    obtain ⟨σ, hσ⟩ := extend_aut ht φ
    have := hσ (MvPolynomial.X i0)
    simp [φ, φf, i0] at this
    rw [hz σ] at this
    simp at this

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := fixed_rat
