import OMAReductions.R_mo_485683_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Assemble compatible spatial implementations on factorial grids into a rational action. -/

namespace OMA.R_mo_485683_R1_H3_R1_H1_R1

open OMA.S_mo_485683

theorem grid_succ (n : ℕ) (k : ℤ) :
    ((k * ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) / (((n + 1).factorial : ℕ) : ℚ) =
      (k : ℚ) / (n.factorial : ℚ) := by
  simp only [Nat.factorial_succ, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  rw [mul_comm ((n + 1 : ℕ) : ℚ), mul_div_mul_right _ _ (by positivity)]

theorem grid_mul (n : ℕ) (k : ℤ) :
    (k : ℝ) * (((1 : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ) =
      (((k : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ) := by
  push_cast
  ring

theorem grid_exists (q : ℚ) : ∃ (n : ℕ) (k : ℤ), q = (k : ℚ) / (n.factorial : ℚ) := by
  obtain ⟨a, ha⟩ := Nat.dvd_factorial q.pos (Nat.le_refl q.den)
  refine ⟨q.den, q.num * (a : ℤ), ?_⟩
  have ha0 : a ≠ 0 := by
    intro h
    exact (Nat.factorial_ne_zero _) (by simpa [h] using ha)
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  conv_lhs => rw [← Rat.num_div_den q]
  rw [ha]
  push_cast
  rw [mul_div_mul_right _ _ haq]

open scoped ENNReal InnerProductSpace

theorem map_positive {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : VonNeumannAlgebra E) (a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (T : N.toStarSubalgebra) (hT : (T : E →L[ℂ] E).IsPositive) :
    (a T : E →L[ℂ] E).IsPositive := by
  let : IsClosed (N.toStarSubalgebra : Set (E →L[ℂ] E)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← N.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  have hNonneg := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hT
  have hMem : CFC.sqrt (T : E →L[ℂ] E) ∈ N.toStarSubalgebra := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ hNonneg]
    exact cfc_mem _ T.property
  let S : N.toStarSubalgebra := ⟨_, hMem⟩
  have hRoot : star S * S = T := by
    apply Subtype.ext
    change star (CFC.sqrt (T : E →L[ℂ] E)) * CFC.sqrt (T : E →L[ℂ] E) = T
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (T : E →L[ℂ] E))).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hNonneg
  have hMap : (a T : E →L[ℂ] E) = star (a S : E →L[ℂ] E) * (a S : E →L[ℂ] E) := by
    rw [← hRoot, map_mul, map_star]
    rfl
  rw [hMap]
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mp (star_mul_self_nonneg _)

theorem exp_scale_add (s t : ℝ) :
    ENNReal.ofReal (Real.exp (s + t)) =
      ENNReal.ofReal (Real.exp s) * ENNReal.ofReal (Real.exp t) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem prod_zpow {A B : Type} [Group A] [Group B]
    (a : A) (b : B) (k : ℤ) : (a, b) ^ k = (a ^ k, b ^ k) :=
  Prod.ext (map_zpow (MonoidHom.fst A B) (a, b) k) (map_zpow (MonoidHom.snd A B) (a, b) k)

set_option maxHeartbeats 1600000 in
theorem scale_zpow {G : Type} [Group G] {N : VonNeumannAlgebra (H G ℕ)}
    (a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (s : ℝ)
    (ha : ScalesTrace a (Real.exp s)) (k : ℤ) :
    ScalesTrace (a ^ k) (Real.exp ((k : ℝ) * s)) := by
  let L : Subgroup (Multiplicative ℝ × (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)) := {
    carrier := {p | ScalesTrace p.2 (Real.exp p.1.toAdd)}
    one_mem' := by
      intro T hT
      change stabilizedTrace (T : Op G ℕ) = ENNReal.ofReal (Real.exp 0) * _
      simp
    mul_mem' := by
      intro x y hx hy T hT
      change stabilizedTrace (x.2 (y.2 T) : Op G ℕ) =
        ENNReal.ofReal (Real.exp (x.1.toAdd + y.1.toAdd)) * stabilizedTrace (T : Op G ℕ)
      rw [hx (y.2 T) (map_positive N y.2 T hT), hy T hT, exp_scale_add, mul_assoc]
    inv_mem' := by
      intro x hx T hT
      change stabilizedTrace (x.2.symm T : Op G ℕ) =
        ENNReal.ofReal (Real.exp (-x.1.toAdd)) * stabilizedTrace (T : Op G ℕ)
      have h := hx (x.2.symm T) (map_positive N x.2.symm T hT)
      rw [StarAlgEquiv.apply_symm_apply] at h
      rw [h, ← mul_assoc, ← exp_scale_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one, one_mul] }

  have haL : (Multiplicative.ofAdd s, a) ∈ L := ha
  have hp := L.zpow_mem haL k
  rw [prod_zpow] at hp
  change ScalesTrace (a ^ k) (Real.exp (k • s)) at hp
  simpa only [zsmul_eq_mul] using hp

/-- Choose coherent roots with small increments on the square-integrable elements. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G]
    (M : VonNeumannAlgebra (H G Unit)) (N : VonNeumannAlgebra (H G ℕ)),
    (∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) →
    (M : Set (Op G Unit)) = bicommutant (translations G Unit) →
    (N : Set (Op G ℕ)) = bicommutant (translations G ℕ ∪ matrixUnits G) →
    ¬ HasCartan M →
    (∀ r > (0 : ℝ), ∃ a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra, ScalesTrace a r) →
    ∃ D : ℕ → N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra,
      (∀ n, D (n + 1) ^ (n + 1) = D n) ∧
      (∀ n, ScalesTrace (D n) (Real.exp (1 / (n.factorial : ℚ) : ℚ))) ∧
      ∀ (T : N.toStarSubalgebra), stabilizedTrace (star (T : Op G ℕ) * (T : Op G ℕ)) ≠ ⊤ →
        ∀ ε > (0 : ℝ), ∃ δ : ℝ, 0 < δ ∧
          ∀ (n : ℕ) (k : ℤ),
            let q : ℝ := ((k : ℚ) / (n.factorial : ℚ) : ℚ)
            |q| < δ →
              let Δ : Op G ℕ := (Real.exp (-q / 2) : ℂ) • ((D n ^ k) T : Op G ℕ) - (T : Op G ℕ)
              stabilizedTrace (star Δ * Δ) < ENNReal.ofReal ε

/-- Combine nested cyclic representations into a representation of the rationals. -/
def H2 : Prop :=
  ∀ (B : Type) [Group B] (a : ℕ → B), (∀ n, a (n + 1) ^ (n + 1) = a n) →
    ∃ f : Multiplicative ℚ →* B, ∀ (n : ℕ) (k : ℤ),
      f (Multiplicative.ofAdd ((k : ℚ) / (n.factorial : ℚ))) = a n ^ k

/-- Realize the given trace-scaling roots as spatial implementations. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (N : VonNeumannAlgebra (H G ℕ)),
    (N : Set (Op G ℕ)) = bicommutant (translations G ℕ ∪ matrixUnits G) →
    ∀ (D : ℕ → N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra),
      (∀ n, D (n + 1) ^ (n + 1) = D n) →
      (∀ n, ScalesTrace (D n) (Real.exp (1 / (n.factorial : ℚ) : ℚ))) →
      (∀ (T : N.toStarSubalgebra), stabilizedTrace (star (T : Op G ℕ) * (T : Op G ℕ)) ≠ ⊤ →
        ∀ ε > (0 : ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (k : ℤ),
          let q : ℝ := ((k : ℚ) / (n.factorial : ℚ) : ℚ)
          |q| < δ →
            let Δ : Op G ℕ := (Real.exp (-q / 2) : ℂ) • ((D n ^ k) T : Op G ℕ) - (T : Op G ℕ)
            stabilizedTrace (star Δ * Δ) < ENNReal.ofReal ε) →
      ∃ (E : Type) (nE : NormedAddCommGroup E),
        letI := nE
        ∃ (iE : InnerProductSpace ℂ E) (cE : CompleteSpace E),
          letI := iE
          letI := cE
          ∃ (K : VonNeumannAlgebra E) (ρ : N.toStarSubalgebra ≃⋆ₐ[ℂ] K.toStarSubalgebra)
            (j : H G ℕ →ₗᵢ[ℂ] E) (U : ℕ → E ≃ₗᵢ[ℂ] E),
            (∀ (T : N.toStarSubalgebra) ξ, j ((T : Op G ℕ) ξ) =
              (ρ T : E →L[ℂ] E) (j ξ)) ∧
            (∀ n, U (n + 1) ^ (n + 1) = U n) ∧
            (∀ n k (T : N.toStarSubalgebra),
              (U n ^ (k : ℤ)).conjStarAlgEquiv (ρ T : E →L[ℂ] E) =
                (ρ ((D n ^ k) T) : E →L[ℂ] E)) ∧
            ∀ (v : E) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
              ∀ (n : ℕ) (k : ℤ), |(((k : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ)| < δ →
                dist ((U n ^ k) v) v < ε

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_485683_R1_H3_R1.H1 := by
  intro h1 h2 h3 G _ _ M N hICC hM hN hNoCartan hFull
  obtain ⟨D, hD, hScale, hNear⟩ := h1 G M N hICC hM hN hNoCartan hFull
  obtain ⟨E, nE, iE, cE, K, ρ, j, U, hj, hU, hConj, hNearU⟩ :=
    h3 G N hN D hD hScale hNear
  let := nE
  let := iE
  let := cE
  let grid (n : ℕ) (k : ℤ) : ℚ := (k : ℚ) / (n.factorial : ℚ)
  obtain ⟨F, hF⟩ := h2 (E ≃ₗᵢ[ℂ] E) U hU
  obtain ⟨A, hA⟩ := h2 (N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) D hD
  let u (q : ℚ) := F (Multiplicative.ofAdd q)
  let d (q : ℚ) := A (Multiplicative.ofAdd q)
  have hu0 (v : E) : u 0 v = v := by
    change F 1 v = v
    rw [map_one]
    rfl
  have huAdd (p q : ℚ) (v : E) : u (p + q) v = u p (u q v) := by
    change F (Multiplicative.ofAdd p * Multiplicative.ofAdd q) v = _
    rw [map_mul]
    rfl
  refine ⟨E, nE, iE, cE, K, ρ, j, u, d, hj, hu0, huAdd, ?_, ?_, ?_⟩
  · intro v
    rw [Metric.continuousAt_iff, hu0]
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := hNearU v ε hε
    use δ, hδ
    intro q hq
    obtain ⟨n, k, hk⟩ := grid_exists q
    rw [hk] at hq ⊢
    change dist (F (Multiplicative.ofAdd (grid n k)) v) v < ε
    rw [hF]
    exact hnear n k (by simpa only [Rat.dist_eq, Rat.cast_zero, sub_zero] using hq)
  · intro q T
    obtain ⟨n, k, rfl⟩ := grid_exists q
    change (F (Multiplicative.ofAdd (grid n k))).conjStarAlgEquiv (ρ T : E →L[ℂ] E) =
      (ρ (A (Multiplicative.ofAdd (grid n k)) T) : E →L[ℂ] E)
    rw [hF, hA]
    exact hConj n k T
  · intro q
    obtain ⟨n, k, rfl⟩ := grid_exists q
    change ScalesTrace (A (Multiplicative.ofAdd (grid n k))) _
    rw [hA]
    have hk := scale_zpow (D n) (grid n 1 : ℝ) (hScale n) k
    simpa only [grid, Int.cast_one, grid_mul] using hk

end OMA.R_mo_485683_R1_H3_R1_H1_R1
