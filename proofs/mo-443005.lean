import OMAStatements.S_mo_443005

open OMA.S_mo_443005

namespace OMA.P443005

open Matrix

variable {k : ℕ}

theorem β_add_l (S : Matrix (Fin k) (Fin k) ℝ) (u u' w : Fin k → ℝ) :
    β S (u + u') w = β S u w + β S u' w := by
  simp [β, add_dotProduct]

theorem β_add_r (S : Matrix (Fin k) (Fin k) ℝ) (u w w' : Fin k → ℝ) :
    β S u (w + w') = β S u w + β S u w' := by
  simp [β, mulVec_add, dotProduct_add]

theorem β_smul_l (S : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u w : Fin k → ℝ) :
    β S (c • u) w = c * β S u w := by
  simp [β, smul_dotProduct]

theorem β_smul_r (S : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u w : Fin k → ℝ) :
    β S u (c • w) = c * β S u w := by
  simp [β, mulVec_smul, dotProduct_smul]

theorem β_symm (S : Matrix (Fin k) (Fin k) ℝ) (hS : Sᵀ = S) (u w : Fin k → ℝ) :
    β S w u = β S u w := by
  unfold β
  rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]

theorem β_orth (S g : Matrix (Fin k) (Fin k) ℝ) (hg : gᵀ * S * g = S) (w w' : Fin k → ℝ) :
    β S (g *ᵥ w) (g *ᵥ w') = β S w w' := by
  unfold β
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc, hg,
    ← dotProduct_mulVec]

theorem n_iso (S : Matrix (Fin k) (Fin k) ℝ) (hS : Sᵀ = S) (u : Fin k → ℝ)
    (v v' : ℝ × (Fin k → ℝ) × ℝ) : B S (nmap S u v) (nmap S u v') = B S v v' := by
  obtain ⟨x, w, y⟩ := v
  obtain ⟨x', w', y'⟩ := v'
  simp only [B, nmap]
  simp only [β_add_l, β_add_r, β_smul_l, β_smul_r]
  have h := β_symm S hS u w
  linear_combination y' * h

theorem n_e (S : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) : nmap S u e = e := by
  simp [nmap, e, β]

theorem n_hom (S : Matrix (Fin k) (Fin k) ℝ) (hS : Sᵀ = S) (u u' : Fin k → ℝ)
    (v : ℝ × (Fin k → ℝ) × ℝ) : nmap S u (nmap S u' v) = nmap S (u + u') v := by
  obtain ⟨x, w, y⟩ := v
  simp only [nmap, Prod.mk.injEq]
  refine ⟨?_, ?_, trivial⟩
  · simp only [β_add_l, β_add_r, β_smul_l, β_smul_r]
    have h := β_symm S hS u u'
    linear_combination y / 2 * h
  · rw [smul_add]
    abel

theorem m_part (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.det ≠ 0) (g : Matrix (Fin k) (Fin k) ℝ)
    (hg : gᵀ * S * g = S) :
    (∀ v v' : ℝ × (Fin k → ℝ) × ℝ, B S (mmap g v) (mmap g v') = B S v v') ∧
      mmap g e = e ∧
      (∀ (u : Fin k → ℝ) (v : ℝ × (Fin k → ℝ) × ℝ),
        mmap g (nmap S u v) = nmap S (g *ᵥ u) (mmap g v)) ∧
      (g.det = 1 ∨ g.det = -1) := by
  refine ⟨fun v v' => ?_, ?_, fun u v => ?_, ?_⟩
  · simp only [B, mmap]
    rw [β_orth S g hg]
  · simp [mmap, e]
  · obtain ⟨x, w, y⟩ := v
    simp only [mmap, nmap, Prod.mk.injEq]
    refine ⟨?_, ?_, trivial⟩
    · rw [β_orth S g hg, β_orth S g hg]
    · rw [mulVec_add, mulVec_smul]
  · have h := congrArg Matrix.det hg
    rw [det_mul, det_mul, det_transpose] at h
    have h2 : (g.det - 1) * (g.det + 1) = 0 := by
      have : S.det * ((g.det - 1) * (g.det + 1)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hS
      · exact h0
    rcases mul_eq_zero.1 h2 with h0 | h0
    · left; linarith
    · right; linarith

theorem a_part (S : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (ht : t ≠ 0) :
    (∀ v v' : ℝ × (Fin k → ℝ) × ℝ, B S (amap t v) (amap t v') = B S v v') ∧
      amap (k := k) t e = t • e ∧
      (∀ (u : Fin k → ℝ) (v : ℝ × (Fin k → ℝ) × ℝ),
        amap t (nmap S u v) = nmap S (t • u) (amap t v)) ∧
      (t • (1 : Matrix (Fin k) (Fin k) ℝ)).det = t ^ k := by
  refine ⟨fun v v' => ?_, ?_, fun u v => ?_, ?_⟩
  · have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    simp only [B, amap]
    linear_combination (v.1 * v'.2.2 + v.2.2 * v'.1) * hinv
  · simp [amap, e]
  · obtain ⟨x, w, y⟩ := v
    simp only [amap, nmap, Prod.mk.injEq]
    refine ⟨?_, ?_, trivial⟩
    · have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
      simp only [β_smul_l, β_smul_r]
      linear_combination (t * β S u u * y / 2) * hinv
    · have hy : t⁻¹ * y * t = y := by field_simp
      rw [smul_smul, hy]
  · rw [det_smul, det_one, mul_one, Fintype.card_fin]

end OMA.P443005

open OMA.P443005 in
theorem OMA.solution : type_of% @OMA.S_mo_443005.main :=
  fun _ S hS hdet => ⟨n_iso S hS, n_e S, n_hom S hS, m_part S hdet, a_part S⟩
