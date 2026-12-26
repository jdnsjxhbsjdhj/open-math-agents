import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Reduction R2 of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2`

Decomposes the 5-Selmer rank statistics hypothesis into three independent theorems:
1. `H1`: Mordell–Weil theorem over `ℚ` (finite generation of `E(ℚ)`).
2. `H2`: Formula (5.1.1) of [PPVW2016] (asymptotic count of reduced Weierstrass models of naive
   height at most `H` with leading constant `2^(4/3) * 3^(-3/2) / ζ(10)`).
3. `H3`: Bhargava–Shankar Theorems 1 & 6 with 5-descent and Dokchitser–Dokchitser 5-parity,
   formulated directly on the volume scale `(2^(4/3) * 3^(-3/2) / ζ(10)) * H^(5/6)` via a
   parity-flipping involution on a subfamily of density at least `0.5501`.

Unconditionally proved inside this file:
- `riemannZeta_ten_re_pos` and `curveDensityConst_pos`: positivity of the asymptotic curve density
  constant `2^(4/3) * 3^(-3/2) / ζ(10)`.
- `finite_quot_five_of_finite`, `five_pow_finrank_le_card_quot`, `finrank_le_of_quot_five_card_le`:
  5-descent rank inequality `5 ^ finrank ℤ G ≤ Nat.card (G ⧸ 5G)` for finitely generated `ℤ`-modules.
- `involution_parity_card`: exact half-cardinality `2 * (F.filter P).card = F.card` for any
  involution `τ` preserving `F` and flipping `P`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter
open scoped BigOperators Topology

lemma riemannZeta_ten_re_pos : 0 < (riemannZeta 10).re := by
  simpa using riemannZeta_re_pos_of_one_lt (x := (10 : ℝ)) (by norm_num)

lemma curveDensityConst_pos :
    0 < (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)) riemannZeta_ten_re_pos

lemma finite_quot_five_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let Q := G ⧸ N
  have h5 : ∀ y : Q, (5 : ℤ) • y = 0 := by
    intro y
    obtain ⟨g, rfl⟩ := N.mkQ_surjective y
    rw [← N.mkQ.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g, rfl⟩
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ Q)
  let f : (s → Fin 5) → Q := fun c => ∑ x : s, (c x : ℤ) • x.1
  refine Finite.of_surjective f ?_
  intro y
  have hy : y ∈ Submodule.span ℤ (s : Set Q) := by rw [hs]; trivial
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hy
  let c : s → Fin 5 := fun x => ⟨(g x.1 % 5).toNat, by omega⟩
  refine ⟨c, ?_⟩
  dsimp [f]
  have hterm : ∀ x : s, (c x : ℤ) • x.1 = g x.1 • x.1 := by
    intro x
    have hrem : (c x : ℤ) = g x.1 % 5 := by
      change (((g x.1 % 5).toNat : ℕ) : ℤ) = g x.1 % 5
      omega
    have hdiv : g x.1 = 5 * (g x.1 / 5) + g x.1 % 5 := by omega
    calc (c x : ℤ) • x.1
        = (g x.1 % 5) • x.1 := by rw [hrem]
      _ = (5 * (g x.1 / 5) + g x.1 % 5) • x.1 := by
          rw [add_smul, mul_smul, smul_comm, h5 x.1, smul_zero, zero_add]
      _ = g x.1 • x.1 := by rw [← hdiv]
  calc ∑ x : s, (c x : ℤ) • x.1
      = ∑ x : s, g x.1 • x.1 := Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ x ∈ s, g x • x := Finset.sum_coe_sort s (fun x => g x • x)
    _ = y := hg

lemma five_pow_finrank_le_card_quot (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    5 ^ Module.finrank ℤ G ≤
      Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  have : Finite (G ⧸ N) := finite_quot_five_of_finite G
  let F := G ⧸ Submodule.torsion ℤ G
  have : Module.Finite ℤ F := inferInstance
  have : Module.IsTorsionFree ℤ F := Submodule.QuotientTorsion.instIsTorsionFree
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ F
  have hr : r = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin r) ℤ F := Module.finBasis ℤ F
  let φ : G →ₗ[ℤ] (Fin r → ZMod 5) :=
    { toFun := fun g i => (b.equivFun ((Submodule.torsion ℤ G).mkQ g) i : ZMod 5)
      map_add' := fun g₁ g₂ => by
        ext i
        simp only [map_add, Pi.add_apply, Int.cast_add]
      map_smul' := fun c g => by
        ext i
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul,
          RingHom.id_apply] }
  have h5z : (5 : ZMod 5) = 0 := by decide
  have hker : N ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change (φ ((5 : ℤ) • g)) i = 0
    rw [φ.map_smul]
    simp [zsmul_eq_mul, h5z]
  let ψ : (G ⧸ N) →ₗ[ℤ] (Fin r → ZMod 5) := N.liftQ φ hker
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨g, hg⟩ :=
      (Submodule.torsion ℤ G).mkQ_surjective (b.equivFun.symm (fun i => ((v i).val : ℤ)))
    refine ⟨N.mkQ g, ?_⟩
    change φ g = v
    ext i
    change (b.equivFun ((Submodule.torsion ℤ G).mkQ g) i : ZMod 5) = v i
    rw [hg, b.equivFun.apply_symm_apply]
    exact ZMod.natCast_zmod_val (v i)
  have hcard := Nat.card_le_card_of_surjective ψ hsurj
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  rw [hr] at hcard
  exact hcard

lemma finrank_le_of_quot_five_card_le (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    {k : ℕ} (hk : Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) ≤ 5 ^ k) :
    Module.finrank ℤ G ≤ k := by
  have hpow : 5 ^ Module.finrank ℤ G ≤ 5 ^ k := (five_pow_finrank_le_card_quot G).trans hk
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 5)).mp hpow

lemma involution_parity_card {α : Type*} [DecidableEq α] (F : Finset α)
    (P : α → Prop) [DecidablePred P] (τ : α → α)
    (hmem : ∀ x ∈ F, τ x ∈ F)
    (hinv : ∀ x ∈ F, τ (τ x) = x)
    (hflip : ∀ x ∈ F, P (τ x) ↔ ¬ P x) :
    2 * (F.filter P).card = F.card := by
  have hbij : (F.filter P).card = (F.filter fun x => ¬ P x).card := by
    refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxF, hxP⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hmem x hxF, ?_⟩
      exact (hflip x hxF).not.mpr (not_not.mpr hxP)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := hinv x₁ (Finset.mem_filter.mp hx₁).1
      have h2 := hinv x₂ (Finset.mem_filter.mp hx₂).1
      rw [← h1, ← h2, heq]
    · intro y hy
      obtain ⟨hyF, hynP⟩ := Finset.mem_filter.mp hy
      refine ⟨τ y, Finset.mem_filter.mpr ⟨hmem y hyF, (hflip y hyF).mpr hynP⟩, hinv y hyF⟩
  have htot := Finset.card_filter_add_card_filter_not (s := F) P
  omega

/-- **Mordell–Weil Theorem over `ℚ`**: for every rational elliptic curve `E`, its group of
rational points `E(ℚ)` is finitely generated over `ℤ`. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve, Module.Finite ℤ E.toWeierstrass.Point

/-- **Formula (5.1.1) of [PPVW2016]**: the number of reduced Weierstrass models of naive height
at most `H` is asymptotic to `2^(4/3) * 3^(-3/2) / ζ(10) * H ^ (5 / 6)`. -/
def H2 : Prop :=
  atTop.Tendsto (fun H : ℕ ↦ ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ))
    (𝓝 ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re))

/-- **Bhargava–Shankar Theorems 1 & 6 with 5-descent and Dokchitser–Dokchitser 5-parity**:
there exists a 5-Selmer rank upper bound `s : RatEllipticCurve → ℕ` dominating `|E(ℚ)/5E(ℚ)|`
such that on the volume scale `(2^(4/3) * 3^(-3/2) / ζ(10)) * H ^ (5 / 6)`, the total 5-Selmer
count is at most `(6 + ε) * c * H ^ (5 / 6)` and `heightLE H` contains a parity-paired subfamily
`F` of size at least `(0.5501 - ε) * c * H ^ (5 / 6)`. -/
def H3 : Prop :=
  ∃ s : RatEllipticCurve → ℕ,
    (∀ E : RatEllipticCurve,
      let Q := E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)
      Finite Q ∧ Nat.card Q ≤ 5 ^ s E) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
        (∑ E ∈ T, (5 : ℝ) ^ s E) ≤
          (6 + ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) *
            (H : ℝ) ^ (5 / 6 : ℝ) ∧
        ∃ (F : Finset RatEllipticCurve) (τ : RatEllipticCurve → RatEllipticCurve),
          F ⊆ T ∧
          (∀ E ∈ F, τ E ∈ F) ∧
          (∀ E ∈ F, τ (τ E) = E) ∧
          (∀ E ∈ F, Odd (s (τ E)) ↔ ¬ Odd (s E)) ∧
          (0.5501 - ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) *
            (H : ℝ) ^ (5 / 6 : ℝ) ≤ (F.card : ℝ)

theorem main :
    H1 → H2 → H3 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1.H2 := by
  classical
  intro hmw hcount hbs
  obtain ⟨s, hs_dom, hs_stat⟩ := hbs
  refine ⟨s, ?_, ?_⟩
  · intro E
    have : Module.Finite ℤ E.toWeierstrass.Point := hmw E
    exact finrank_le_of_quot_five_card_le E.toWeierstrass.Point (hs_dom E).2
  · let ε : ℝ := 1 / 1000000
    have hε : 0 < ε := by norm_num
    let c : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re
    have hc : 0 < c := curveDensityConst_pos
    have hlo : ∀ᶠ H : ℕ in atTop,
        (1 - ε) * c < ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) :=
      hcount.eventually (eventually_gt_nhds (show (1 - ε) * c < c by nlinarith))
    have hhi : ∀ᶠ H : ℕ in atTop,
        ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) < (1 + ε) * c :=
      hcount.eventually (eventually_lt_nhds (show c < (1 + ε) * c by nlinarith))
    filter_upwards [hs_stat ε hε, hlo, hhi, eventually_ge_atTop 1] with H hdata hHlo hHhi hH1 T hT
    have hHpos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hH1) _
    have hcard_eq : (heightLE H).ncard = T.card := by
      rw [← hT, Set.ncard_coe_finset]
    rw [hcard_eq] at hHlo hHhi
    have hTlo : (1 - ε) * c * (H : ℝ) ^ (5 / 6 : ℝ) < (T.card : ℝ) := by
      have h := (lt_div_iff₀ hHpos).mp hHlo
      linarith
    have hThi : (T.card : ℝ) < (1 + ε) * c * (H : ℝ) ^ (5 / 6 : ℝ) := by
      have h := (div_lt_iff₀ hHpos).mp hHhi
      linarith
    obtain ⟨hmean, F, τ, hFT, hτmem, hτinv, hτflip, hFcard⟩ := hdata T hT
    change (∑ E ∈ T, (5 : ℝ) ^ s E) ≤ (6 + ε) * c * (H : ℝ) ^ (5 / 6 : ℝ) at hmean
    change (0.5501 - ε) * c * (H : ℝ) ^ (5 / 6 : ℝ) ≤ (F.card : ℝ) at hFcard
    have hMpos : 0 < c * (H : ℝ) ^ (5 / 6 : ℝ) := mul_pos hc hHpos
    have hpar : 2 * (F.filter fun E ↦ Odd (s E)).card = F.card := by
      convert involution_parity_card F (fun E ↦ Odd (s E)) τ hτmem hτinv hτflip
    have hsub : (F.filter fun E ↦ Odd (s E)) ⊆ (T.filter fun E ↦ Odd (s E)) :=
      Finset.filter_subset_filter _ hFT
    have hodd_le : ((F.filter fun E ↦ Odd (s E)).card : ℝ) ≤
        ((T.filter fun E ↦ Odd (s E)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hparR : 2 * ((F.filter fun E ↦ Odd (s E)).card : ℝ) = (F.card : ℝ) := by
      exact_mod_cast hpar
    constructor
    · nlinarith [hmean, hTlo, hMpos]
    · nlinarith [hFcard, hparR, hodd_le, hThi, hMpos]

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2
