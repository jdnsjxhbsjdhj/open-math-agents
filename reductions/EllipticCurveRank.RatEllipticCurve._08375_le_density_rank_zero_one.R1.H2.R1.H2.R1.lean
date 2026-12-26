import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
Reduction of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2`.

Separates:
1. `H1`: Weak Mordell-Weil theorem for multiplication by 5 on rational elliptic curves.
2. `H2`: Zero-density sparsity of rational elliptic curves with a nontrivial rational 5-torsion point.
3. `H3`: Bhargava-Shankar Theorems 1 and 6 combined with Dokchitser-Dokchitser 5-parity via the
   height-preserving quadratic-twist involution `(A, B) ↦ (A, -B)`.

Unconditionally proved inside this reduction:
- `natCard_quot_five_eq_five_pow_log`: whenever `G / 5G` is finite, `Nat.card (G / 5G) = 5 ^ Nat.log 5 (Nat.card (G / 5G))`
  via the canonical `ZMod 5`-vector space structure on `G / 5G`.
- `two_mul_filter_card_of_involution`: exact 50/50 split for any fixed-point-free involution
  flipping a predicate on a finite set.
- `main`: combines `H1`, `H2`, and `H3` via the parity-lifted rank function and the
  height-preserving involution `(A, B) ↦ (A, -B)` to produce a subfamily `F ⊆ T` of density at
  least `0.5501 - ε` on which `Odd (s E)` holds for exactly half of the curves.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter
open scoped BigOperators Classical

private lemma five_nsmul_eq_zero_quot (G : Type*) [AddCommGroup G]
    (y : G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) : (5 : ℕ) • y = 0 := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  obtain ⟨g, rfl⟩ := N.mkQ_surjective y
  change (5 : ℕ) • N.mkQ g = 0
  rw [← natCast_zsmul, ← N.mkQ.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨g, rfl⟩

private lemma nsmul_mod_five_quot (G : Type*) [AddCommGroup G] (n : ℕ)
    (y : G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) : (n % 5) • y = n • y := by
  have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  conv_rhs => rw [hdiv, add_nsmul, mul_nsmul, five_nsmul_eq_zero_quot G y, smul_zero, zero_add]

private lemma natCard_quot_five_eq_five_pow_log (G : Type*) [AddCommGroup G]
    (hfin : Finite (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G))) :
    Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) =
      5 ^ Nat.log 5 (Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G))) := by
  let Q := G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let _ : Module (ZMod 5) Q :=
    { smul := fun a y => a.val • y
      one_smul := fun y => by
        change (1 : ZMod 5).val • y = y
        have h1 : (1 : ZMod 5).val = 1 := by decide
        rw [h1, one_nsmul]
      mul_smul := fun a b y => by
        change (a * b).val • y = a.val • (b.val • y)
        rw [ZMod.val_mul, nsmul_mod_five_quot, Nat.mul_comm, mul_nsmul]
      smul_zero := fun a => smul_zero a.val
      smul_add := fun a x y => smul_add a.val x y
      add_smul := fun a b y => by
        change (a + b).val • y = a.val • y + b.val • y
        rw [ZMod.val_add, nsmul_mod_five_quot, add_nsmul]
      zero_smul := fun y => by
        change (0 : ZMod 5).val • y = 0
        have h0 : (0 : ZMod 5).val = 0 := by decide
        rw [h0, zero_nsmul] }
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard : Nat.card Q = 5 ^ Module.finrank (ZMod 5) Q := by
    rw [Nat.card_eq_fintype_card]
    exact (FiniteField.pow_finrank_eq_card 5 Q).symm
  change Nat.card Q = 5 ^ Nat.log 5 (Nat.card Q)
  rw [hcard, Nat.log_pow (by decide : 1 < 5)]

private lemma two_mul_filter_card_of_involution {α : Type*} [DecidableEq α] (F : Finset α)
    (τ : α → α) (P : α → Prop) [DecidablePred P]
    (hinv : ∀ x, τ (τ x) = x)
    (hclosed : ∀ x ∈ F, τ x ∈ F)
    (hflip : ∀ x ∈ F, P (τ x) ↔ ¬ P x) :
    2 * (F.filter P).card = F.card := by
  have hbij : (F.filter P).card = (F.filter fun x => ¬ P x).card := by
    refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hclosed x hx.1, fun h => (hflip x hx.1).mp h hx.2⟩
    · intro x₁ _ x₂ _ h
      have := congrArg τ h
      simpa [hinv] using this
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨τ y, ?_, hinv y⟩
      rw [Finset.mem_filter]
      refine ⟨hclosed y hy.1, ?_⟩
      have hfy := hflip (τ y) (hclosed y hy.1)
      rw [hinv] at hfy
      exact not_not.mp (fun hn => hy.2 (hfy.mpr hn))
  have hdisj : Disjoint (F.filter P) (F.filter fun x => ¬ P x) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : F.filter P ∪ (F.filter fun x => ¬ P x) = F := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hpart : (F.filter P).card + (F.filter fun x => ¬ P x).card = F.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

private lemma ratEllipticCurve_ext {E₁ E₂ : RatEllipticCurve}
    (hA : E₁.A = E₂.A) (hB : E₁.B = E₂.B) : E₁ = E₂ := by
  cases E₁
  cases E₂
  simp only at hA hB
  subst hA
  subst hB
  rfl

/-- Weak Mordell-Weil theorem for multiplication by 5 on rational elliptic curves. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    Finite (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point))

/-- Rational elliptic curves with a nontrivial rational 5-torsion point have asymptotic density 0. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
      ((T.filter fun E => ∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0).card : ℝ) ≤
        ε * (T.card : ℝ)

/-- Bhargava-Shankar Theorems 1 and 6 with Dokchitser-Dokchitser 5-parity via the quadratic twist
involution `(A, B) ↦ (A, -B)`. -/
def H3 : Prop :=
  ∃ w : RatEllipticCurve → Bool,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
        (∑ E ∈ T, (5 : ℝ) ^ (
          let r := Nat.log 5 (Nat.card (E.toWeierstrass.Point ⧸
            LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)))
          if (Odd r ↔ ((w E = true) ≠ (∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0)))
          then r else r + 1)) ≤ (6 + ε) * (T.card : ℝ) ∧
        (0.5501 - ε) * (T.card : ℝ) ≤
          ((T.filter fun E => ∀ E' : RatEllipticCurve, E'.A = E.A → E'.B = -E.B → w E' = !w E).card : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1.H2 := by
  classical
  intro hmw htors hbs
  obtain ⟨w, hw⟩ := hbs
  let has5 (E : RatEllipticCurve) : Prop :=
    ∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0
  let r5 (E : RatEllipticCurve) : ℕ :=
    Nat.log 5 (Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)))
  let s (E : RatEllipticCurve) : ℕ :=
    if (Odd (r5 E) ↔ ((w E = true) ≠ has5 E)) then r5 E else r5 E + 1
  let τ (E : RatEllipticCurve) : RatEllipticCurve :=
    { A := E.A
      B := -E.B
      reduced := fun p hp h => E.reduced p hp ⟨h.1, dvd_neg.mp h.2⟩
      Δ_ne_zero := by simpa [neg_sq] using E.Δ_ne_zero }
  have hτ_inv : ∀ E, τ (τ E) = E := fun E => ratEllipticCurve_ext rfl (neg_neg E.B)
  have hτ_height : ∀ E, (τ E).naiveHeight = E.naiveHeight := fun E => by
    simp [naiveHeight, τ]
  have hs_ge : ∀ E, r5 E ≤ s E := fun E => by
    dsimp [s]
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ _
  have hs_odd : ∀ E, Odd (s E) ↔ ((w E = true) ≠ has5 E) := fun E => by
    dsimp [s]
    split_ifs with h
    · exact h
    · rw [Nat.odd_add_one]
      by_cases h1 : Odd (r5 E)
      · simp [h1] at h ⊢
        exact h
      · simp [h1] at h ⊢
        exact h
  refine ⟨s, ?_, ?_⟩
  · intro E
    refine ⟨hmw E, ?_⟩
    rw [natCard_quot_five_eq_five_pow_log E.toWeierstrass.Point (hmw E)]
    exact Nat.pow_le_pow_right (by decide : 0 < 5) (hs_ge E)
  · intro ε hε
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    filter_upwards [hw δ hδ, htors δ hδ] with H hdata h5t T hT
    obtain ⟨hmean, hflip_dens⟩ := hdata T hT
    have hTnonneg : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg T.card
    have hTclosed : ∀ E ∈ T, τ E ∈ T := by
      intro E hE
      have hmem : E ∈ heightLE H := hT ▸ (Finset.mem_coe.mpr hE)
      have hmem' : τ E ∈ heightLE H := by
        change (τ E).naiveHeight ≤ H
        rw [hτ_height]
        exact hmem
      exact Finset.mem_coe.mp (hT.symm ▸ hmem')
    refine ⟨?_, ?_⟩
    · have hmean' : (∑ E ∈ T, (5 : ℝ) ^ s E) ≤ (6 + δ) * (T.card : ℝ) := by
        simpa only [s, r5, has5] using hmean
      dsimp [δ] at hmean'
      nlinarith
    · let F : Finset RatEllipticCurve :=
        T.filter fun E => w (τ E) = !w E ∧ ¬ has5 E ∧ ¬ has5 (τ E)
      have hFT : F ⊆ T := Finset.filter_subset _ T
      have hFclosed : ∀ E ∈ F, τ E ∈ F := by
        intro E hE
        rw [Finset.mem_filter] at hE ⊢
        rcases hE with ⟨hET, hwflip, hn1, hn2⟩
        refine ⟨hTclosed E hET, ?_, hn2, ?_⟩
        · rw [hτ_inv, hwflip, Bool.not_not]
        · rwa [hτ_inv]
      have hFflip : ∀ E ∈ F, Odd (s (τ E)) ↔ ¬ Odd (s E) := by
        intro E hE
        rw [Finset.mem_filter] at hE
        rcases hE with ⟨_, hwflip, hn1, hn2⟩
        rw [hs_odd, hs_odd]
        have h1 : ((w E = true) ≠ has5 E) ↔ (w E = true) := by simp [hn1]
        have h2 : ((w (τ E) = true) ≠ has5 (τ E)) ↔ (w (τ E) = true) := by simp [hn2]
        rw [h1, h2, hwflip]
        cases w E <;> simp
      have hhalf_nat : 2 * (F.filter fun E => Odd (s E)).card = F.card :=
        two_mul_filter_card_of_involution F τ (fun E => Odd (s E)) hτ_inv hFclosed hFflip
      have hhalf_real : (0.5 - ε) * (F.card : ℝ) ≤
          ((F.filter fun E => Odd (s E)).card : ℝ) := by
        have hEq : (2 : ℝ) * ((F.filter fun E => Odd (s E)).card : ℝ) = (F.card : ℝ) := by
          exact_mod_cast hhalf_nat
        have hF0 : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg F.card
        nlinarith
      let S : Finset RatEllipticCurve :=
        T.filter fun E => ∀ E' : RatEllipticCurve, E'.A = E.A → E'.B = -E.B → w E' = !w E
      let B1 : Finset RatEllipticCurve := T.filter fun E => has5 E
      let B2 : Finset RatEllipticCurve := T.filter fun E => has5 (τ E)
      have hB2eq : B2.card = B1.card := by
        refine Finset.card_bij (fun E _ => τ E) ?_ ?_ ?_
        · intro E hE
          rw [Finset.mem_filter] at hE ⊢
          exact ⟨hTclosed E hE.1, hE.2⟩
        · intro E1 _ E2 _ h
          have := congrArg τ h
          simpa [hτ_inv] using this
        · intro E hE
          rw [Finset.mem_filter] at hE
          refine ⟨τ E, ?_, hτ_inv E⟩
          rw [Finset.mem_filter]
          exact ⟨hTclosed E hE.1, by simpa [hτ_inv] using hE.2⟩
      have hSsub : S ⊆ F ∪ (B1 ∪ B2) := by
        intro E hE
        rw [Finset.mem_filter] at hE
        by_cases h1 : has5 E
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hE.1, h1⟩))
        · by_cases h2 : has5 (τ E)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hE.1, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hE.1, hE.2 (τ E) rfl rfl, h1, h2⟩)
      have hScard : S.card ≤ F.card + B1.card + B2.card := by
        calc S.card ≤ (F ∪ (B1 ∪ B2)).card := Finset.card_le_card hSsub
          _ ≤ F.card + (B1 ∪ B2).card := Finset.card_union_le _ _
          _ ≤ F.card + (B1.card + B2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = F.card + B1.card + B2.card := by omega
      have hScardR : (S.card : ℝ) ≤ (F.card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) := by
        exact_mod_cast hScard
      have hB2R : (B2.card : ℝ) = (B1.card : ℝ) := by exact_mod_cast hB2eq
      have hB1R : (B1.card : ℝ) ≤ δ * (T.card : ℝ) := by
        simpa only [B1, has5] using h5t T hT
      have hSR : (0.5501 - δ) * (T.card : ℝ) ≤ (S.card : ℝ) := by
        simpa only [S] using hflip_dens
      have hFdens : (0.5501 - ε) * (T.card : ℝ) ≤ (F.card : ℝ) := by
        dsimp [δ] at hB1R hSR
        nlinarith
      exact ⟨F, hFT, hFdens, by convert hhalf_real⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1
