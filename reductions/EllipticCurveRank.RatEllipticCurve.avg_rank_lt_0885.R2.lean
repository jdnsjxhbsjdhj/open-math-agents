import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.PID
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

/-!
Reduction R2 of `EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885`.

Decomposes Bhargava-Shankar Theorem 3 into four independent pillars:
1. `H1`: PPVW height-counting asymptotic for `RatEllipticCurve`.
2. `H2`: Mordell-Weil finite generation over `ℚ` (stated once, not duplicated across branches).
3. `H3`: Global 5-quotient sum bound on the `H^(5/6)` volume scale (Bhargava-Shankar Theorem 1).
4. `H4`: Congruence subfamily of density at least `5501/10000` with 5-Selmer parity and mean at most `6`
   on the `H^(5/6)` volume scale (Bhargava-Shankar Theorem 6 and Dokchitser-Dokchitser parity).

Credit: @bigdegenenergy
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter Finset
open scoped BigOperators Topology

private lemma nat_cast_finsum_real {α : Type*} (f : α → ℕ) :
    ((∑ᶠ x, f x : ℕ) : ℝ) = ∑ᶠ x, (f x : ℝ) :=
  (Nat.castAddMonoidHom ℝ).map_finsum_of_injective Nat.cast_injective f

private lemma riemannZeta_ten_re_pos : 0 < (riemannZeta 10).re := by
  let s : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (10 : ℕ)
  have h10 : riemannZeta (10 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    simpa using zeta_nat_eq_tsum_of_gt_one (k := 10) (by decide)
  have hcast : (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    rw [show (s : ℂ) = ∑' n : ℕ, ((1 / (n : ℝ) ^ (10 : ℕ) : ℝ) : ℂ) from
      Complex.ofReal_tsum (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ))]
    congr 1
    ext n
    push_cast
    rfl
  have hre : (riemannZeta 10).re = s := by
    rw [h10, ← hcast, Complex.ofReal_re]
  rw [hre]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h1 : (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) ≤ s :=
    hsum.le_tsum 1 (fun n _ => by positivity)
  linarith [show (0 : ℝ) < (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) by norm_num]

private lemma height_const_pos :
    0 < 2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re := by
  exact div_pos (mul_pos (by positivity) (by positivity)) riemannZeta_ten_re_pos

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases Nat.eq_zero_or_pos E.A.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos E.B.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

private lemma finite_quot_five_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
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

private lemma five_pow_finrank_le_card_quot (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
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

private lemma rank_zero_of_card_quot_le_one (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    (hcard : Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) ≤ 1) :
    Module.finrank ℤ G = 0 := by
  have hpow : 5 ^ Module.finrank ℤ G ≤ 1 := (five_pow_finrank_le_card_quot G).trans hcard
  by_contra h0
  have h5 : 5 ^ 1 ≤ 5 ^ Module.finrank ℤ G :=
    Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.pos_of_ne_zero h0)
  omega

private lemma linear_rank_bound (n : ℕ) :
    20 * (n : ℝ) ≤ (5 : ℝ) ^ n + 15 := by
  have hsucc (k : ℕ) : 20 * ((k : ℝ) + 1) ≤ (5 : ℝ) ^ (k + 1) + 15 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      simp only [Nat.cast_succ, pow_succ] at ih ⊢
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  cases n with
  | zero => norm_num
  | succ n => simpa only [Nat.cast_succ] using hsucc n

private lemma corrected_rank_bound (n : ℕ) :
    20 * (n : ℝ) + 16 * (if n = 0 then (1 : ℝ) else 0) ≤ (5 : ℝ) ^ n + 15 := by
  by_cases hn : n = 0
  · subst hn; norm_num
  · simpa only [if_neg hn, mul_zero, add_zero] using linear_rank_bound n

private lemma sum_corrected_rank_bound {α : Type*} (s : Set α) (hs : s.Finite) (r : α → ℕ) :
    20 * (∑ᶠ x : s, (r x.1 : ℝ)) + 16 * ({x ∈ s | r x = 0}.ncard : ℝ) ≤
      (∑ᶠ x : s, (5 : ℝ) ^ r x.1) + 15 * (s.ncard : ℝ) := by
  classical
  have hz : {x ∈ s | r x = 0} = (↑(hs.toFinset.filter fun x => r x = 0) : Set α) := by
    ext x; simp
  rw [finsum_set_coe_eq_finsum_mem (f := fun x => (r x : ℝ)),
    finsum_set_coe_eq_finsum_mem (f := fun x => (5 : ℝ) ^ r x),
    finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
  rw [hz, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card s hs]
  have hsum := Finset.sum_le_sum (s := hs.toFinset) (fun x _ => corrected_rank_bound (r x))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith [hsum]

private lemma weight_five_even (k : ℕ) :
    5 + (if Even k then 20 else 0) ≤ 5 ^ k + (if k = 0 then 24 else 0) := by
  rcases k with _ | k
  · decide
  rcases k with _ | k
  · decide
  have h := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ k + 2 by omega)
  change 5 + (if Even (k + 2) then 20 else 0) ≤ 5 ^ (k + 2) + (if k + 2 = 0 then 24 else 0)
  rw [if_neg (by omega : k + 2 ≠ 0), add_zero]
  split <;> omega

private lemma tally_five_even {α : Type*} (F : Finset α) (s : α → ℕ) :
    5 * F.card + 20 * (F.filter fun E => Even (s E)).card ≤
      (∑ E ∈ F, 5 ^ s E) + 24 * (F.filter fun E => s E = 0).card := by
  have h := Finset.sum_le_sum (s := F) (fun E _ => weight_five_even (s E))
  have h1 : (∑ E ∈ F, if Even (s E) then 20 else 0) =
      20 * (F.filter fun E => Even (s E)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h2 : (∑ E ∈ F, if s E = 0 then 24 else 0) =
      24 * (F.filter fun E => s E = 0).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    h1, h2] at h
  linarith

/-- Formula 5.1.1 of PPVW2016: asymptotic count of rational elliptic curves by naive height. -/
def H1 : Prop :=
  Tendsto (fun H : ℕ => ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ))
    atTop (𝓝 (2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re))

/-- Mordell-Weil theorem over Q: every rational elliptic curve has finitely generated group of rational points. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve, Module.Finite ℤ E.toWeierstrass.Point

/-- Bhargava-Shankar Theorem 1 on the volume scale: global 5-quotient sum bound over heightLE H. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : heightLE H,
      (Nat.card (E.1.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) : ℝ)) ≤
      (6 + ε) * (2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) *
        (H : ℝ) ^ (5 / 6 : ℝ)

/-- Bhargava-Shankar Theorem 6 with Dokchitser-Dokchitser parity on the volume scale. -/
def H4 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
    ∃ (F : Finset RatEllipticCurve) (s : RatEllipticCurve → ℕ),
      (F : Set RatEllipticCurve) ⊆ heightLE H ∧
      (∀ E ∈ F,
        Nat.card (E.toWeierstrass.Point ⧸
          LinearMap.range ((5 : ℤ) • LinearMap.id :
            E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) ≤ 5 ^ s E) ∧
      ((5501 / 10000 : ℝ) - δ) *
          (2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) *
          (H : ℝ) ^ (5 / 6 : ℝ) ≤ (F.card : ℝ) ∧
      ((1 / 2 : ℝ) - δ) * (F.card : ℝ) ≤ ((F.filter fun E => Even (s E)).card : ℝ) ∧
      (∑ E ∈ F, (5 : ℝ) ^ s E) ≤ (6 + δ) * (F.card : ℝ)

theorem main : H1 → H2 → H3 → H4 → type_of% @EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885 := by
  classical
  intro hcount hmw hglobal hsubfam
  set c₀ : ℝ := 2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re
  have hc₀ : 0 < c₀ := height_const_pos
  have hε1 : (0 : ℝ) < (1 / 1000000 : ℝ) * c₀ := by positivity
  have hcount_ev : ∀ᶠ H : ℕ in atTop,
      (1 - (1 / 1000000 : ℝ)) * (c₀ * (H : ℝ) ^ (5 / 6 : ℝ)) ≤ ((heightLE H).ncard : ℝ) ∧
      ((heightLE H).ncard : ℝ) ≤ (1 + (1 / 1000000 : ℝ)) * (c₀ * (H : ℝ) ^ (5 / 6 : ℝ)) := by
    have hball : ∀ᶠ H : ℕ in atTop,
        |((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) - c₀| < (1 / 1000000 : ℝ) * c₀ := by
      have hnhds := Metric.tendsto_atTop.mp hcount ((1 / 1000000 : ℝ) * c₀) hε1
      rcases hnhds with ⟨N₀, hN₀⟩
      filter_upwards [eventually_ge_atTop N₀] with H hH
      simpa [Real.dist_eq] using hN₀ H hH
    filter_upwards [hball, eventually_ge_atTop 1] with H hH h1
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hHpos _
    have hlo : (1 - (1 / 1000000 : ℝ)) * c₀ ≤ ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) := by
      linarith [(abs_lt.mp hH).1]
    have hhi : ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) ≤ (1 + (1 / 1000000 : ℝ)) * c₀ := by
      linarith [(abs_lt.mp hH).2]
    constructor
    · have := (le_div_iff₀ hpow).mp hlo
      linarith
    · have := (div_le_iff₀ hpow).mp hhi
      linarith
  have hev : ∀ᶠ H : ℕ in atTop,
      (∑ᶠ E : heightLE H, (E.1.rank : ℝ)) / ((heightLE H).ncard : ℝ) ≤ (88499 / 100000 : ℝ) := by
    filter_upwards [hcount_ev, hglobal (1 / 100000) (by norm_num),
      hsubfam (1 / 100000) (by norm_num), eventually_ge_atTop 1] with H hcnt hglob hfam h1
    set V : ℝ := c₀ * (H : ℝ) ^ (5 / 6 : ℝ)
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hVpos : 0 < V := mul_pos hc₀ (Real.rpow_pos_of_pos hHpos _)
    have hNlo : (1 - (1 / 1000000 : ℝ)) * V ≤ ((heightLE H).ncard : ℝ) := hcnt.1
    have hNhi : ((heightLE H).ncard : ℝ) ≤ (1 + (1 / 1000000 : ℝ)) * V := hcnt.2
    have hNpos : (0 : ℝ) < ((heightLE H).ncard : ℝ) := by linarith
    have hfin : (heightLE H).Finite := heightLE_finite H
    have : Finite (heightLE H) := hfin.to_subtype
    let : Fintype (heightLE H) := Fintype.ofFinite (heightLE H)
    have h5sum : (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) ≤
        ∑ᶠ E : heightLE H,
          (Nat.card (E.1.toWeierstrass.Point ⧸
            LinearMap.range ((5 : ℤ) • LinearMap.id :
              E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) : ℝ) := by
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      refine Finset.sum_le_sum fun E _ => ?_
      have : Module.Finite ℤ E.1.toWeierstrass.Point := hmw E.1
      exact_mod_cast five_pow_finrank_le_card_quot E.1.toWeierstrass.Point
    have h5boundV : (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) ≤
        (6 + (1 / 100000 : ℝ)) * V := by
      simpa [V, mul_assoc] using h5sum.trans hglob
    have h5avg : (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) / ((heightLE H).ncard : ℝ) ≤
        (6 + (1 / 100000 : ℝ)) / (1 - (1 / 1000000 : ℝ)) := by
      rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 1 - 1 / 1000000)]
      nlinarith [h5boundV, hNlo]
    obtain ⟨F, s, hFsub, hFq, hFcard, hFeven, hFmean⟩ := hfam
    let Z := F.filter fun E => s E = 0
    let R := {E ∈ heightLE H | E.rank = 0}
    have hZsub : (Z : Set RatEllipticCurve) ⊆ R := by
      intro E hE
      obtain ⟨hEF, hs0⟩ := Finset.mem_filter.mp hE
      have hEU : E ∈ heightLE H := hFsub hEF
      have hq1 : Nat.card (E.toWeierstrass.Point ⧸
          LinearMap.range ((5 : ℤ) • LinearMap.id :
            E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) ≤ 1 := by
        simpa [hs0] using hFq E hEF
      have : Module.Finite ℤ E.toWeierstrass.Point := hmw E
      exact ⟨hEU, rank_zero_of_card_quot_le_one E.toWeierstrass.Point hq1⟩
    have hRfin : R.Finite := hfin.subset fun _ hE => hE.1
    have hZR : (Z.card : ℝ) ≤ (R.ncard : ℝ) := by
      exact_mod_cast (by simpa using Set.ncard_le_ncard hZsub hRfin : Z.card ≤ R.ncard)
    have htally : 5 * (F.card : ℝ) + 20 * ((F.filter fun E => Even (s E)).card : ℝ) ≤
        (∑ E ∈ F, (5 : ℝ) ^ s E) + 24 * (Z.card : ℝ) := by
      have htR : ((5 * F.card + 20 * (F.filter fun E => Even (s E)).card : ℕ) : ℝ) ≤
          (((∑ E ∈ F, 5 ^ s E) + 24 * Z.card : ℕ) : ℝ) := by
        exact_mod_cast (by convert tally_five_even F s)
      push_cast at htR
      exact htR
    have hlinF : (9 - 21 * (1 / 100000 : ℝ)) * (F.card : ℝ) ≤ 24 * (R.ncard : ℝ) := by
      linarith [htally, hFeven, hFmean, hZR]
    have hFcardV : ((5501 / 10000 : ℝ) - 1 / 100000) * V ≤ (F.card : ℝ) := by
      simpa [V, mul_assoc] using hFcard
    have hRN : (9 - 21 * (1 / 100000 : ℝ)) * ((5501 / 10000 : ℝ) - 1 / 100000) *
        ((heightLE H).ncard : ℝ) ≤ 24 * (1 + (1 / 1000000 : ℝ)) * (R.ncard : ℝ) := by
      nlinarith [hlinF, hFcardV, hNhi]
    have hRavg : (9 - 21 * (1 / 100000 : ℝ)) * ((5501 / 10000 : ℝ) - 1 / 100000) /
        (24 * (1 + (1 / 1000000 : ℝ))) ≤ (R.ncard : ℝ) / ((heightLE H).ncard : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 24 * (1 + 1 / 1000000)) hNpos]
      linarith [hRN]
    have hsum := sum_corrected_rank_bound (heightLE H) hfin rank
    have hnorm :
        20 * ((∑ᶠ E : heightLE H, (E.1.rank : ℝ)) / ((heightLE H).ncard : ℝ)) +
          16 * ((R.ncard : ℝ) / ((heightLE H).ncard : ℝ)) ≤
        (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) / ((heightLE H).ncard : ℝ) + 15 := by
      have hd := div_le_div_of_nonneg_right hsum hNpos.le
      simpa only [add_div, mul_div_assoc, div_self hNpos.ne', mul_one] using hd
    linarith [hnorm, h5avg, hRavg]
  have hnonneg (H : ℕ) :
      0 ≤ (∑ᶠ E : heightLE H, (E.1.rank : ℝ)) / ((heightLE H).ncard : ℝ) :=
    div_nonneg (finsum_nonneg fun E => Nat.cast_nonneg E.1.rank) (Nat.cast_nonneg _)
  have hlim : atTop.limsup
      (fun H : ℕ => (∑ᶠ E : heightLE H, (E.1.rank : ℝ)) / ((heightLE H).ncard : ℝ)) ≤
        (88499 / 100000 : ℝ) :=
    Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop hnonneg) hev
  simpa only [nat_cast_finsum_real] using
    (lt_of_le_of_lt hlim (by norm_num : (88499 / 100000 : ℝ) < 0.885))

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2
