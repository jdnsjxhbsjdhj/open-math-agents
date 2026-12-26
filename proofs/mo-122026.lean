import OMAStatements.S_mo_122026

/-!
# Rigidity, niceness criterion, and critical-line obstruction for Galois classes of L-functions

Source: https://mathoverflow.net/questions/122026
Credit: @Kay0k1

Proof of the exact group-theoretic niceness criterion, Euclidean plane rigidity, and the
critical-line counterexample to niceness.
-/

private lemma isom_inner_eq {f : ℝ × ℝ → ℝ × ℝ} (hf : OMA.S_mo_122026.IsEuclidIsom f)
    (h0 : f (0, 0) = (0, 0)) (p q : ℝ × ℝ) :
    (f p).1 * (f q).1 + (f p).2 * (f q).2 = p.1 * q.1 + p.2 * q.2 := by
  have hp := hf p (0, 0)
  have hq := hf q (0, 0)
  have hpq := hf p q
  rw [h0] at hp hq
  dsimp at hp hq hpq
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_122026.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ x₀ Z
    dsimp only
    let GZ := OMA.S_mo_122026.setStab G X Z
    let NZ := OMA.S_mo_122026.ptStab G X Z
    let G0 := OMA.S_mo_122026.baseStab G X x₀ Z
    let π : G0 →* GZ ⧸ NZ := (QuotientGroup.mk' NZ).comp G0.subtype
    have hsurj : Function.Surjective π ↔
        ∀ g : GZ, ∃ h : GZ, h.1 • x₀ = x₀ ∧ g⁻¹ * h ∈ NZ := by
      constructor
      · intro hs g
        rcases hs (QuotientGroup.mk g) with ⟨⟨h, hh0⟩, hh⟩
        refine ⟨h, hh0, ?_⟩
        change QuotientGroup.mk h = QuotientGroup.mk g at hh
        rw [QuotientGroup.eq] at hh
        exact inv_mem_iff.mp (by simpa [mul_assoc] using hh)
      · intro hex q
        induction q using QuotientGroup.induction_on with
        | H g =>
          rcases hex g with ⟨h, hh0, hmem⟩
          refine ⟨⟨h, hh0⟩, ?_⟩
          change QuotientGroup.mk h = QuotientGroup.mk g
          rw [QuotientGroup.eq]
          have := inv_mem hmem
          simpa using this
    have hinj : Function.Injective π ↔
        ∀ g : GZ, g.1 • x₀ = x₀ → g ∈ NZ → g = 1 := by
      rw [injective_iff_map_eq_one]
      constructor
      · intro hi g hg0 hgN
        have h1 : π ⟨g, hg0⟩ = 1 := by
          change QuotientGroup.mk g = 1
          exact (QuotientGroup.eq_one_iff g).mpr hgN
        exact congr_arg Subtype.val (hi ⟨g, hg0⟩ h1)
      · intro htriv ⟨g, hg0⟩ h1
        change QuotientGroup.mk g = 1 at h1
        have hgN := (QuotientGroup.eq_one_iff g).mp h1
        exact Subtype.ext (htriv g hg0 hgN)
    refine ⟨hsurj, hinj, ?_⟩
    constructor
    · rintro ⟨hi, hs⟩ g
      rcases hsurj.mp hs g with ⟨h, hh0, hhN⟩
      refine ⟨h, ⟨hh0, hhN⟩, ?_⟩
      rintro h' ⟨hh'0, hh'N⟩
      have hdiff : h⁻¹ * h' ∈ OMA.S_mo_122026.ptStab G X Z := by
        have := mul_mem (inv_mem hhN) hh'N
        simpa [mul_assoc] using this
      have hfix : (h⁻¹ * h').1 • x₀ = x₀ := by
        change (h.1⁻¹ * h'.1) • x₀ = x₀
        rw [mul_smul, hh'0]
        have := congr_arg (h.1⁻¹ • ·) hh0
        simpa [inv_smul_smul] using this.symm
      have heq1 := (hinj.mp hi) (h⁻¹ * h') hfix hdiff
      exact (eq_of_inv_mul_eq_one heq1).symm
    · intro huniq
      refine ⟨?_, ?_⟩
      · rw [hinj]
        intro g hg0 hgN
        rcases huniq 1 with ⟨u, _, hu⟩
        have h1 : u = 1 := (hu 1 ⟨one_smul G x₀, by simp⟩).symm
        have hg : g = u := hu g ⟨hg0, by simpa using hgN⟩
        exact hg.trans h1
      · rw [hsurj]
        intro g
        rcases huniq g with ⟨h, hh, _⟩
        exact ⟨h, hh⟩
  · intro f z₁ z₂ hf h0 h1 h2 hdet p
    have e1 := isom_inner_eq hf h0 p z₁
    have e2 := isom_inner_eq hf h0 p z₂
    rw [h1] at e1
    rw [h2] at e2
    have hx : (f p).1 - p.1 = 0 := by
      have : ((f p).1 - p.1) * (z₁.1 * z₂.2 - z₁.2 * z₂.1) = 0 := by
        linear_combination z₂.2 * e1 - z₁.2 * e2
      exact (mul_eq_zero.mp this).resolve_right hdet
    have hy : (f p).2 - p.2 = 0 := by
      have : ((f p).2 - p.2) * (z₁.1 * z₂.2 - z₁.2 * z₂.1) = 0 := by
        linear_combination z₁.1 * e2 - z₂.1 * e1
      exact (mul_eq_zero.mp this).resolve_right hdet
    ext
    · linarith
    · linarith
  · intro ψ hψ hlat h0
    have h1 := hψ (0, 0) (1 / 2, 0)
    have hz0 := hlat 0
    simp only [Int.cast_zero] at hz0
    rw [h0, hz0] at h1
    norm_num at h1
