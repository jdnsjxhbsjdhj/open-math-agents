import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Reduction of positive-twist rank-at-least-2 density zero to the 16-descent quotient
invariant `|8 * (E^d(Q) / 16 E^d(Q))|` on positive squarefree twists:
1. `H1`: Smith's density-zero bound for squarefree positive twists with `|8 * (E^d(Q) / 16 E^d(Q))| >= 4`.
2. `H2`: Mordell-Weil 16-descent lower bound: `rank E^d(Q) >= 2` implies `|8 * (E^d(Q) / 16 E^d(Q))| >= 4`.
3. `H3`: Square-class invariance of `|8 * (E^d(Q) / 16 E^d(Q))|` under `a |-> b^2 * a`.
In `main`, we propagate `H1` from squarefree positive integers to all positive integers via
the summable majorant `1 / b^2` (using `H3`) and compare with `2 <= E.twistRank d` (using `H2`). -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2

open EllipticCurveRank Finset Filter
open scoped Topology Classical

private lemma square_saturation (T : ℕ → Prop)
    (hinvar : ∀ a b : ℕ, 0 < a → 0 < b → T (b ^ 2 * a) → T a)
    (hdens : Tendsto
      (fun H : ℕ ↦ (((Icc 1 H).filter (fun a ↦ Squarefree a ∧ T a)).card : ℝ) / (H : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun H : ℕ ↦ (((Icc 1 H).filter T).card : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
  classical
  let A (m : ℕ) : Finset ℕ := (Icc 1 m).filter (fun a ↦ Squarefree a ∧ T a)
  let f (H b : ℕ) : ℝ := ((A (H / b ^ 2)).card : ℝ) / (H : ℝ)
  have hAc (m : ℕ) : (A m).card ≤ m := by
    simpa [Nat.card_Icc] using card_le_card (filter_subset (fun a ↦ Squarefree a ∧ T a) (Icc 1 m))
  have hnonneg (H b : ℕ) : 0 ≤ f H b := by dsimp [f]; positivity
  have hfbound (H b : ℕ) : ‖f H b‖ ≤ 1 / (b : ℝ) ^ 2 := by
    rw [Real.norm_of_nonneg (hnonneg H b)]
    by_cases hH : H = 0
    · simp [hH, f]
    by_cases hb : b = 0
    · simp [hb, f, A]
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH
    have hbpos : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
    have hle : (A (H / b ^ 2)).card * b ^ 2 ≤ H :=
      (Nat.mul_le_mul_right (b ^ 2) (hAc (H / b ^ 2))).trans (Nat.div_mul_le_self H (b ^ 2))
    apply (div_le_div_iff₀ hHpos hbpos).mpr
    simpa using (show ((A (H / b ^ 2)).card : ℝ) * (b : ℝ) ^ 2 ≤ (H : ℝ) by exact_mod_cast hle)
  have hterm (b : ℕ) : Tendsto (fun H : ℕ ↦ f H b) atTop (𝓝 0) := by
    by_cases hb : b = 0
    · simp [hb, f, A]
    have hL := Nat.tendsto_div_const_atTop (pow_ne_zero 2 hb)
    have hup := hdens.comp hL
    apply squeeze_zero' (Eventually.of_forall (fun H ↦ hnonneg H b)) _ hup
    filter_upwards [hL.eventually_ge_atTop 1] with H hHp
    have hdiv : H / b ^ 2 ≤ H := Nat.div_le_self H (b ^ 2)
    have hp : (0 : ℝ) < ((H / b ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < H / b ^ 2 by omega)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp (by exact_mod_cast hdiv)
  have hdom : Summable (fun b : ℕ ↦ (1 : ℝ) / (b : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have htot : Tendsto (fun H : ℕ ↦ ∑' b : ℕ, f H b) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ : ℕ ↦ (0 : ℝ))
      hdom hterm (Eventually.of_forall hfbound)
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ by positivity)) _ htot
  filter_upwards [eventually_ge_atTop 1] with H hH
  let V : Finset ℕ := (Icc 1 H).filter T
  let S (b : ℕ) : Finset ℕ := (A (H / b ^ 2)).image (fun a ↦ b ^ 2 * a)
  have hsub : V ⊆ (Icc 1 H).biUnion S := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnIcc, hnT⟩
    obtain ⟨hnpos, hnH⟩ := mem_Icc.mp hnIcc
    obtain ⟨a, b, hapos, hbpos, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos hnpos
    have hb2 : b ≤ b ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_right b hbpos
    have hbH : b ≤ H := hb2.trans ((Nat.le_mul_of_pos_right (b ^ 2) hapos).trans (heq ▸ hnH))
    refine mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨hbpos, hbH⟩, mem_image.mpr ⟨a, ?_, heq⟩⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hapos, (Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩,
      hsq, hinvar a b hapos hbpos (heq ▸ hnT)⟩
    simpa [Nat.mul_comm] using heq.trans_le hnH
  have hcard : V.card ≤ ∑ b ∈ Icc 1 H, (A (H / b ^ 2)).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ ↦ card_image_le)))
  have hsum : Summable (f H) := Summable.of_norm_bounded hdom (hfbound H)
  calc
    (V.card : ℝ) / (H : ℝ)
        ≤ ((∑ b ∈ Icc 1 H, (A (H / b ^ 2)).card : ℕ) : ℝ) / (H : ℝ) := by gcongr
    _ = ∑ b ∈ Icc 1 H, f H b := by simp [f, Nat.cast_sum, sum_div]
    _ ≤ ∑' b : ℕ, f H b := hsum.sum_le_tsum _ (fun b _ ↦ hnonneg H b)

/-- Squarefree positive twists for which `|8 * (E^a(Q) / 16 E^a(Q))| >= 4` have density zero. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    Tendsto
      (fun H : ℕ ↦
        (((Icc 1 H).filter (fun a : ℕ ↦
          Squarefree a ∧
          4 ≤ (let M := (E.quadraticTwist (a : ℤ)).Point
               let Q := M ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
               Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q)))))).card : ℝ) /
          (H : ℝ))
      atTop (𝓝 0)

/-- Mordell-Weil 16-descent lower bound: rank at least 2 implies `|8 * (E^d(Q) / 16 E^d(Q))| >= 4`. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ), 0 < d →
    2 ≤ E.twistRank d →
    4 ≤ (let M := (E.quadraticTwist d).Point
         let Q := M ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
         Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q))))

/-- Square-class invariance of the 16-descent quotient cardinality under positive square scaling. -/
def H3 : Prop :=
  ∀ (E : RatEllipticCurve) (a b : ℕ), 0 < a → 0 < b →
    (let M := (E.quadraticTwist ((b ^ 2 * a : ℕ) : ℤ)).Point
     let Q := M ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
     Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q)))) =
    (let M := (E.quadraticTwist (a : ℤ)).Point
     let Q := M ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
     Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q))))

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1.H1 := by
  intro h1 h2 h3 E
  let T (a : ℕ) : Prop :=
    4 ≤ (let M := (E.quadraticTwist (a : ℤ)).Point
         let Q := M ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
         Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q))))
  have hinvar (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : T (b ^ 2 * a) → T a := by
    dsimp only [T]
    rw [h3 E a b ha hb]
    exact id
  have hTdens : Tendsto (fun H : ℕ ↦ (((Icc 1 H).filter T).card : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
    have hsat := square_saturation T hinvar (by
      apply (h1 E).congr
      intro H
      apply congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) / (H : ℝ))
      ext a
      simp only [mem_filter, T])
    refine hsat.congr fun H ↦ ?_
    apply congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) / (H : ℝ))
    ext a
    simp only [mem_filter]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTdens
  · exact Eventually.of_forall fun H ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · refine Eventually.of_forall fun H ↦ ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
    let U : Finset ℤ := ((Icc 1 H).filter T).image (fun a : ℕ ↦ (a : ℤ))
    have hsub : {d : ℤ | 0 < d ∧ d ≤ (H : ℤ) ∧ 2 ≤ E.twistRank d} ⊆ (U : Set ℤ) := by
      intro d ⟨hdpos, hdH, hdrank⟩
      have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hdpos.le
      refine mem_coe.mpr (mem_image.mpr ⟨d.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hcast⟩)
      dsimp only [T]
      rw [hcast]
      exact h2 E d hdpos hdrank
    have hle : {d : ℤ | 0 < d ∧ d ≤ (H : ℤ) ∧ 2 ≤ E.twistRank d}.ncard ≤ ((Icc 1 H).filter T).card := by
      calc
        {d : ℤ | 0 < d ∧ d ≤ (H : ℤ) ∧ 2 ≤ E.twistRank d}.ncard
            ≤ (U : Set ℤ).ncard := Set.ncard_le_ncard hsub U.finite_toSet
        _ = U.card := Set.ncard_coe_finset U
        _ = ((Icc 1 H).filter T).card := card_image_of_injective _ Nat.cast_injective
    exact_mod_cast hle

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2
