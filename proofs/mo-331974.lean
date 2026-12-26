import OMAStatements.S_mo_331974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331974.main := by
  intro W _ p
  dsimp only
  let I : Ideal (Polynomial W) := Ideal.span {Polynomial.C p * Polynomial.X}
  let R := Polynomial W ⧸ I
  let mk : Polynomial W →+* R := Ideal.Quotient.mk I
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro hnu hzero
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hzero
    obtain ⟨g, hg⟩ := hzero
    have hc := congrArg (fun f : Polynomial W ↦ f.coeff 1) hg
    simp only [Polynomial.coeff_X_one, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul] at hc
    exact hnu ⟨⟨p, g.coeff 0, hc.symm, by rw [mul_comm]; exact hc.symm⟩, rfl⟩
  · let πW : W →+* W ⧸ Ideal.span {p} := Ideal.Quotient.mk (Ideal.span {p})
    let φ : Polynomial W →+* Polynomial (W ⧸ Ideal.span {p}) := Polynomial.mapRingHom πW
    have hφ_surj : Function.Surjective φ := Polynomial.map_surjective πW Ideal.Quotient.mk_surjective
    have hI_le : I ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      rintro _ rfl
      change φ (Polynomial.C p * Polynomial.X) = 0
      simp [φ, πW, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))]
    let ψ : R →+* Polynomial (W ⧸ Ideal.span {p}) := Ideal.Quotient.lift I φ hI_le
    have hψ_surj : Function.Surjective ψ := fun y ↦ by
      obtain ⟨x, hx⟩ := hφ_surj y
      exact ⟨mk x, hx⟩
    have hker : RingHom.ker ψ = Ideal.span {mk (Polynomial.C p)} := by
      ext r
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      change φ f = 0 ↔ mk f ∈ Ideal.span {mk (Polynomial.C p)}
      constructor
      · intro hf
        have hcoeff : ∀ i : ℕ, ∃ c : W, f.coeff i = p * c := fun i ↦ by
          have hi := congrArg (fun h : Polynomial (W ⧸ Ideal.span {p}) ↦ h.coeff i) hf
          simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
            πW, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi
          exact hi
        choose c hc using hcoeff
        let g : Polynomial W := ∑ i ∈ f.support, Polynomial.monomial i (c i)
        have hfg : Polynomial.C p * g = f := by
          ext i
          rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
          by_cases hmem : i ∈ f.support
          · rw [Finset.sum_eq_single i]
            · rw [Polynomial.coeff_monomial_same, ← hc i]
            · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
            · intro h; exact absurd hmem h
          · have hf0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hmem
            rw [Finset.sum_eq_zero fun j hj ↦ by
              simp [Polynomial.coeff_monomial, show j ≠ i from fun h ↦ hmem (h ▸ hj)],
              mul_zero, hf0]
        rw [← hfg, map_mul]
        exact Ideal.mem_span_singleton.mpr ⟨mk g, rfl⟩
      · intro hmem
        rw [Ideal.mem_span_singleton] at hmem
        obtain ⟨q, hq⟩ := hmem
        change ψ (mk f) = 0
        rw [hq, map_mul]
        have hcp : ψ (mk (Polynomial.C p)) = 0 := by
          change φ (Polynomial.C p) = 0
          simp [φ, πW, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))]
        rw [hcp, zero_mul]
    have hψ_lift := RingHom.quotientKerEquivOfSurjective hψ_surj
    exact ⟨(Ideal.quotEquivOfEq hker.symm).trans hψ_lift⟩
