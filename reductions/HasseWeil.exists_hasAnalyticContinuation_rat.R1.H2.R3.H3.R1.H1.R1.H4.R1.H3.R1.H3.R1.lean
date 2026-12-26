import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Detecting a multiplicative prime with large auxiliary torsion

If the level loses a multiplicative prime, residual compatibility would give
full torsion over extensions preserving the normalised valuation. Scaling
forces all the points to be integral, since a nonintegral point of maximal
abscissa would give a smooth point on a cuspidal fibre. The smooth part on
the nodal fibre is too small to contain the whole plane. A cyclic subgroup
through the node then bounds the prime in terms of the discriminant.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing
open scoped Classical WithZero

private lemma outside_line (l : ℕ) [Fact l.Prime] (U : AddSubgroup (Fin 2 → ZMod l))
    (hu : Nat.card U ≤ l) :
    ∃ f : ZMod l →+ (Fin 2 → ZMod l), Function.Injective f ∧ ∀ i ≠ 0, f i ∉ U := by
  have hi : ∃ i, i ∉ U := by
    by_contra! h
    have eq : U = ⊤ := eq_top_iff.mpr fun i _ => h i
    rw [eq] at hu
    have e : Nat.card (⊤ : AddSubgroup (Fin 2 → ZMod l)) = l^2 := by
      simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [e, sq] at hu
    have hl := (Fact.out : l.Prime)
    exact (lt_mul_of_one_lt_right hl.pos hl.one_lt).not_ge hu
  obtain ⟨x, hx⟩ := hi
  have hne : x ≠ 0 := fun h => hx (h.symm ▸ U.zero_mem)
  let f : ZMod l →+ (Fin 2 → ZMod l) :=
    { toFun := fun i => i • x
      map_zero' := zero_smul _ _
      map_add' := fun i j => add_smul i j x }
  refine ⟨f, smul_left_injective _ hne, fun i hi h => hx ?_⟩
  have h' := ZMod.smul_mem (K := U) h i⁻¹
  change i⁻¹ • i • x ∈ U at h'
  rwa [inv_smul_smul₀ hi] at h'

/-- Arithmetic unramifiedness forced by a hypothetical smaller level. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ N : ℕ, 0 < N →
      (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ N ↔
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) →
      ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) →
        let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        ¬ p ^ 2 ∣ N →
        ∀ h : CuspForm ((Gamma0 (N / p)).map (mapGL ℝ)) 2,
          (∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ τ : ℍ,
            (q : ℂ) * h (ofComplex ((q : ℂ) * (τ : ℂ))) +
              ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, h (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) =
              (E.LFunction q : ℂ) * h τ) →
          h ≠ 0 → ∀ b : ℕ,
          let F := v.adicCompletion ℚ
          let R := v.adicCompletionIntegers ℚ
          let M := (E.baseChange F).minimal R
          ∃ (l : ℕ) (_ : Fact l.Prime) (K : Type) (_ : Field K) (_ : CharZero K)
            (_ : DecidableEq K) (w : Valuation K ℤᵐ⁰) (ι : F →+* K)
            (T : (Fin 2 → ZMod l) →+ (M.map ι).toAffine.Point),
            b < l ∧ w (l : K) = 1 ∧ (∀ z, w (ι z) = (maximalIdeal R).valuation F z) ∧
            Function.Injective T

/-- The smooth part of an integral torsion plane at a cusp or node. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K),
    (∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x ≤ 1) →
    ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → v (l : K) = 1 →
    ∀ T : (Fin 2 → ZMod l) →+ E.toAffine.Point, Function.Injective T →
    (∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) →
    ((∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x < 1) →
      ∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
        T i = .some x y h → v x ≠ 1) ∧
    (v E.Δ < 1 → v E.c₄ = 1 →
      ∃ U : AddSubgroup (Fin 2 → ZMod l), Nat.card U ≤ l ∧
      ∀ i ∉ U, ∀ (x y : K) (h : E.toAffine.Nonsingular x y), T i = .some x y h →
        v (2*y + E.a₁*x + E.a₃) < 1 ∧ v (3*x^2 + 2*E.a₂*x + E.a₄ - E.a₁*y) < 1)

/-- A nonintegral torsion coordinate permits rescaling to a cuspidal fibre. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K),
    (∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x ≤ 1) → E.Δ ≠ 0 →
    ∀ (l : ℕ) [Fact l.Prime] (T : (Fin 2 → ZMod l) →+ E.toAffine.Point), Function.Injective T →
    (¬ ∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) →
    ∃ (D : WeierstrassCurve K) (U : (Fin 2 → ZMod l) →+ D.toAffine.Point),
      Function.Injective U ∧ (∀ x ∈ ({D.a₁,D.a₂,D.a₃,D.a₄,D.a₆} : Set K), v x < 1) ∧
      (∀ (i : Fin 2 → ZMod l) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) ∧
      ∃ (i : Fin 2 → ZMod l) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h ∧ v x = 1

/-- The distinct depths of singular multiples bound the auxiliary prime. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K),
    (∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x ≤ 1) →
    E.Δ ≠ 0 → v E.Δ < 1 → v E.c₄ = 1 →
    ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l →
    ∀ T : ZMod l →+ E.toAffine.Point, Function.Injective T →
    (∀ i : ZMod l, i ≠ 0 → ∀ (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1 ∧
        v (2*y + E.a₁*x + E.a₃) < 1 ∧ v (3*x^2 + 2*E.a₂*x + E.a₄ - E.a₁*y) < 1) →
    l ≤ 2 * (WithZero.log (v E.Δ)).natAbs + 3

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro arithmetic smooth scale depth A B hd E N hN supp v hm p hp f hf
  by_contra hne
  let F := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let M := (E.baseChange F).minimal R
  let w₀ := (maximalIdeal R).valuation F
  let b := 2 * (WithZero.log (w₀ M.Δ)).natAbs + 4
  obtain ⟨l, hp', K, kf, kc, de, w, ι, T, hl, hlw, hbase, ht⟩ :=
    arithmetic A B hd N hN supp v hm hp f hf hne b
  have h5 : 5 ≤ l := by unfold b at hl; omega
  let W := M.map ι
  have hΔ : E.Δ ≠ 0 := by
    have e : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [E, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hd)
  have hM : M.Δ ≠ 0 := by
    unfold M minimal
    rw [variableChange_Δ, WeierstrassCurve.baseChange, map_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _))
      ((map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr hΔ)
  have hw : W.Δ ≠ 0 := by
    unfold W
    rw [map_Δ]
    exact (map_ne_zero_iff ι ι.injective).mpr hM
  have he : w W.Δ = w₀ M.Δ := by unfold W; rw [map_Δ]; exact hbase _
  have hbad : w W.Δ < 1 := he.trans_lt hm.badReduction
  have hunit : w W.c₄ = 1 := by
    unfold W
    rw [map_c₄, hbase]
    exact hm.multiplicativeReduction
  have hi : ∀ x ∈ ({W.a₁,W.a₂,W.a₃,W.a₄,W.a₆} : Set K), w x ≤ 1 := by
    have hv (x : R) : w (ι (algebraMap R F x)) ≤ 1 := by
      rw [hbase]
      exact (maximalIdeal R).valuation_le_one x
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    unfold W at hx
    rw [← baseChange_integralModel_eq R M] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact hv _
  have ht' : ∀ (i : Fin 2 → ZMod l) (x y : K) (h : W.toAffine.Nonsingular x y),
      T i = .some x y h → w x ≤ 1 ∧ w y ≤ 1 := by
    by_contra h
    obtain ⟨D, U, hu, hd', ha, i, x, y, hxy, hu', hx⟩ := scale K w W hi hw l T ht h
    exact (smooth K w D (fun z hz => (hd' z hz).le) l h5 hlw U hu ha).1 hd' i x y hxy hu' hx
  obtain ⟨U, hU, hs⟩ := (smooth K w W hi l h5 hlw T ht ht').2 hbad hunit
  obtain ⟨g, hg, hline⟩ := outside_line l U hU
  have hle := depth K w W hi hw hbad hunit l h5 (T.comp g) (ht.comp hg) (by
    intro i hi x y h hxy
    exact ⟨(ht' _ _ _ h hxy).1, (ht' _ _ _ h hxy).2, hs _ (hline i hi) x y h hxy⟩)
  rw [he] at hle
  unfold b at hl
  omega

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
