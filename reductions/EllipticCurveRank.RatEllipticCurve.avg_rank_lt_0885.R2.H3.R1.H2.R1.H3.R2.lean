import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
Reduction R2 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2.R1.H3

Decomposes the Davenport-Heilbronn L^1 upper bound on 3-torsion of quadratic class groups into
three independent, elementary pillars via the Eisenstein-Bhargava binary cubic correspondence
and Davenport reduction theory:
1. H1: Algebraic map from nontrivial 3-torsion classes in Cl(Q(sqrt(d)))[3] into
   GL_2(Z)-orbits of irreducible integral binary cubic forms of discriminant -27 * fundDisc(d),
   with fibers contained in {x, x^-1}.
2. H2: Davenport Part I upper bound: the set of GL_2(Z)-orbits of irreducible integral binary
   cubic forms with 0 < Disc(f) <= Y is finite of size <= C * Y.
3. H3: Davenport Part II upper bound: the set of GL_2(Z)-orbits of irreducible integral binary
   cubic forms with -Y <= Disc(f) < 0 is finite of size <= C * Y.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2

open Finset
open scoped BigOperators Classical

private def cubicEval (f : ℤ × ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3

private def cubicDisc (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
    27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2

private def cubicAct (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
    3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
      f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
    3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
      f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
    f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 )

private def cubicEquiv (f₁ f₂ : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ cubicAct p q r s f₁ = f₂

private def cubicOrbit (f : ℤ × ℤ × ℤ × ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {g : ℤ × ℤ × ℤ × ℤ | cubicEquiv f g}

private def cubicIrred (f : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → cubicEval f x y ≠ 0

private def fundDisc (d : ℤ) : ℤ :=
  if d % 4 = 1 then d else 4 * d

private lemma cubicAct_id (f : ℤ × ℤ × ℤ × ℤ) : cubicAct 1 0 0 1 f = f := by
  rcases f with ⟨a, b, c, d⟩
  simp only [cubicAct]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cubicDisc_act (p q r s : ℤ) (f : ℤ × ℤ × ℤ × ℤ) :
    cubicDisc (cubicAct p q r s f) = (p * s - q * r) ^ 6 * cubicDisc f := by
  rcases f with ⟨a, b, c, d⟩
  simp only [cubicDisc, cubicAct]
  ring

private lemma cubicDisc_eq_of_equiv {f₁ f₂ : ℤ × ℤ × ℤ × ℤ} (h : cubicEquiv f₁ f₂) :
    cubicDisc f₁ = cubicDisc f₂ := by
  rcases h with ⟨p, q, r, s, hdet, rfl⟩
  rw [cubicDisc_act]
  rcases hdet with h1 | h1 <;> simp [h1]

private lemma mem_cubicOrbit_self (f : ℤ × ℤ × ℤ × ℤ) : f ∈ cubicOrbit f :=
  ⟨1, 0, 0, 1, Or.inl (by ring), cubicAct_id f⟩

private lemma fundDisc_injective : Function.Injective fundDisc := by
  intro d₁ d₂ h
  dsimp only [fundDisc] at h
  split_ifs at h with h1 h2 h2
  · exact h
  · omega
  · omega
  · omega

private lemma sum_ncard_disjoint_le {α β : Type*} (s : Finset α) (F : α → Set β) (T : Set β)
    (hT : T.Finite) (hsub : ∀ a ∈ s, F a ⊆ T)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) :
    (∑ a ∈ s, (F a).ncard) ≤ T.ncard := by
  classical
  have hFfin : ∀ a ∈ s, (F a).Finite := fun a ha => hT.subset (hsub a ha)
  have hsum_eq : (∑ a ∈ s, (F a).ncard) =
      (s.biUnion fun a => if h : a ∈ s then (hFfin a h).toFinset else ∅).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [dif_pos ha, Set.ncard_eq_toFinset_card (F a) (hFfin a ha)]
    · intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      dsimp only [Function.onFun]
      rw [dif_pos ha, dif_pos hb, Finset.disjoint_left]
      intro x hxa hxb
      rw [Set.Finite.mem_toFinset] at hxa hxb
      exact Set.disjoint_left.mp (hdisj a ha b hb hab) hxa hxb
  rw [hsum_eq, Set.ncard_eq_toFinset_card T hT]
  refine Finset.card_le_card ?_
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
  rw [dif_pos ha, Set.Finite.mem_toFinset] at hxa
  exact (Set.Finite.mem_toFinset hT).mpr (hsub a ha hxa)

private lemma card_torsion_sub_one_le_two_mul_ncard {G β : Type*} [Group G]
    (T : Set β) (hT : T.Finite)
    (φ : {x : G // x ^ 3 = 1 ∧ x ≠ 1} → β)
    (hmap : ∀ x, φ x ∈ T)
    (hfiber : ∀ x y, φ x = φ y → y.1 = x.1 ∨ y.1 = x.1⁻¹) :
    Nat.card {x : G // x ^ 3 = 1} - 1 ≤ 2 * T.ncard := by
  classical
  let A := {x : G // x ^ 3 = 1 ∧ x ≠ 1}
  let B := {x : G // x ^ 3 = 1}
  let rep : β → Option A := fun t =>
    if h : ∃ x : A, φ x = t then some (Classical.choose h) else none
  let g : A → hT.toFinset × Bool := fun x =>
    (⟨φ x, (Set.Finite.mem_toFinset hT).mpr (hmap x)⟩, decide (some x = rep (φ x)))
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hφ : φ x = φ y := congrArg (fun p => p.1.1) hxy
    have hb : decide (some x = rep (φ x)) = decide (some y = rep (φ y)) :=
      congrArg Prod.snd hxy
    rw [← hφ] at hb
    have hex : ∃ z : A, φ z = φ x := ⟨x, rfl⟩
    let x₀ : A := Classical.choose hex
    have hx₀ : φ x₀ = φ x := Classical.choose_spec hex
    have hrep : rep (φ x) = some x₀ := dif_pos hex
    rw [hrep] at hb
    have hiff : x = x₀ ↔ y = x₀ := by
      have := decide_eq_decide.mp hb
      simpa [Option.some.injEq] using this
    by_cases hx : x = x₀
    · exact hx.trans (hiff.mp hx).symm
    · have hy : y ≠ x₀ := fun h => hx (hiff.mpr h)
      have hx1 : x.1 = x₀.1 ∨ x.1 = x₀.1⁻¹ := hfiber x₀ x hx₀
      have hy1 : y.1 = x₀.1 ∨ y.1 = x₀.1⁻¹ := hfiber x₀ y (hx₀.trans hφ)
      have hxn : x.1 ≠ x₀.1 := fun h => hx (Subtype.ext h)
      have hyn : y.1 ≠ x₀.1 := fun h => hy (Subtype.ext h)
      rcases hx1 with h | hxinv
      · exact absurd h hxn
      · rcases hy1 with h | hyinv
        · exact absurd h hyn
        · exact Subtype.ext (hxinv.trans hyinv.symm)
  have hA_fin : Finite A := Finite.of_injective g hg_inj
  have hA_le : Nat.card A ≤ 2 * T.ncard := by
    have h1 : Nat.card A ≤ Nat.card (hT.toFinset × Bool) := Nat.card_le_card_of_injective g hg_inj
    have h2 : Nat.card (hT.toFinset × Bool) = 2 * T.ncard := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := hT.toFinset), Fintype.card_coe,
        Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
        Set.ncard_eq_toFinset_card T hT, mul_comm]
    omega
  let e : B ≃ Option A :=
    { toFun := fun x => if h : x.1 = 1 then none else some ⟨x.1, x.2, h⟩
      invFun := fun o => match o with
        | none => ⟨1, one_pow 3⟩
        | some a => ⟨a.1, a.2.1⟩
      left_inv := fun x => by
        dsimp only
        split_ifs with h
        · exact Subtype.ext h.symm
        · rfl
      right_inv := fun o => by
        cases o with
        | none => simp
        | some a => simp [a.2.2] }
  have hB_card : Nat.card B = Nat.card A + 1 := by
    rw [Nat.card_congr e]
    letI : Fintype A := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card (α := Option A), Fintype.card_option,
      Nat.card_eq_fintype_card (α := A)]
  change Nat.card B - 1 ≤ 2 * T.ncard
  omega

/-- Algebraic Eisenstein-Bhargava map: nontrivial 3-torsion elements of Cl(Q(sqrt(d))) map
with fibers contained in {x, x^-1} into GL_2(Z)-orbits of irreducible integral binary cubic
forms of discriminant -27 * fundDisc(d). -/
def H1 : Prop :=
  ∀ d : ℤ, Squarefree d → ∀ h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)),
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
    ∃ φ : {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1 ∧ x ≠ 1} →
        Set (ℤ × ℤ × ℤ × ℤ),
      (∀ x, ∃ f : ℤ × ℤ × ℤ × ℤ,
        φ x = {g | ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
          ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
            3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
              f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
            3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
              f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
            f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 ) = g} ∧
        (∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) →
          f.1 * u ^ 3 + f.2.1 * u ^ 2 * v + f.2.2.1 * u * v ^ 2 + f.2.2.2 * v ^ 3 ≠ 0) ∧
        f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
          27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2 =
          -27 * (if d % 4 = 1 then d else 4 * d)) ∧
      (∀ x y, φ x = φ y → y.1 = x.1 ∨ y.1 = x.1⁻¹)

/-- Davenport Part I upper bound on GL_2(Z)-orbits of irreducible integral binary cubic forms
with positive discriminant 0 < Disc(f) <= Y. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    let disc : ℤ × ℤ × ℤ × ℤ → ℤ := fun f =>
      f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
        27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2
    let S : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
      {O | ∃ f : ℤ × ℤ × ℤ × ℤ,
        O = {g | ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
          ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
            3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
              f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
            3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
              f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
            f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 ) = g} ∧
        (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
          f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3 ≠ 0) ∧
        0 < disc f ∧ disc f ≤ (Y : ℤ)}
    S.Finite ∧ (S.ncard : ℝ) ≤ C * (Y : ℝ)

/-- Davenport Part II upper bound on GL_2(Z)-orbits of irreducible integral binary cubic forms
with negative discriminant -Y <= Disc(f) < 0. -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    let disc : ℤ × ℤ × ℤ × ℤ → ℤ := fun f =>
      f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
        27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2
    let S : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
      {O | ∃ f : ℤ × ℤ × ℤ × ℤ,
        O = {g | ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧
          ( f.1 * p ^ 3 + f.2.1 * p ^ 2 * r + f.2.2.1 * p * r ^ 2 + f.2.2.2 * r ^ 3,
            3 * f.1 * p ^ 2 * q + f.2.1 * (2 * p * q * r + p ^ 2 * s) +
              f.2.2.1 * (q * r ^ 2 + 2 * p * r * s) + 3 * f.2.2.2 * r ^ 2 * s,
            3 * f.1 * p * q ^ 2 + f.2.1 * (q ^ 2 * r + 2 * p * q * s) +
              f.2.2.1 * (2 * q * r * s + p * s ^ 2) + 3 * f.2.2.2 * r * s ^ 2,
            f.1 * q ^ 3 + f.2.1 * q ^ 2 * s + f.2.2.1 * q * s ^ 2 + f.2.2.2 * s ^ 3 ) = g} ∧
        (∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
          f.1 * x ^ 3 + f.2.1 * x ^ 2 * y + f.2.2.1 * x * y ^ 2 + f.2.2.2 * y ^ 3 ≠ 0) ∧
        -((Y : ℤ)) ≤ disc f ∧ disc f < 0}
    S.Finite ∧ (S.ncard : ℝ) ≤ C * (Y : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1.H3 := by
  classical
  rintro hAlg ⟨C₂, hPos⟩ ⟨C₃, hNeg⟩
  set C₂' : ℝ := max C₂ 0
  set C₃' : ℝ := max C₃ 0
  refine ⟨2 + 216 * C₂' + 216 * C₃', fun X hX => ?_⟩
  let S : Set ℤ := {d : ℤ | d.natAbs ≤ X ∧ Squarefree d}
  have hS_fin : S.Finite := by
    refine (Set.finite_Icc (-(X : ℤ)) (X : ℤ)).subset fun d hd => ?_
    have := hd.1
    exact ⟨by omega, by omega⟩
  let val : ℤ → ℕ := fun d =>
    if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
      letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
      Nat.card {x : ClassGroup (NumberField.RingOfIntegers
        (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
    else 1
  rw [finsum_set_coe_eq_finsum_mem (f := fun d => (val d : ℝ)),
    finsum_mem_eq_finite_toFinset_sum (fun d => (val d : ℝ)) hS_fin]
  have hsplit1 : (∑ d ∈ hS_fin.toFinset, (val d : ℝ)) ≤
      (hS_fin.toFinset.card : ℝ) + ∑ d ∈ hS_fin.toFinset, ((val d - 1 : ℕ) : ℝ) := by
    have hpt : ∀ d ∈ hS_fin.toFinset, (val d : ℝ) ≤ 1 + ((val d - 1 : ℕ) : ℝ) := by
      intro d _
      have hnat : val d ≤ 1 + (val d - 1) := by omega
      exact_mod_cast hnat
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hcard_S : (hS_fin.toFinset.card : ℝ) ≤ 2 * (X : ℝ) := by
    have hsub : hS_fin.toFinset ⊆ Finset.Icc (-(X : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (X : ℤ) := by
      intro d hd
      rw [Set.Finite.mem_toFinset] at hd
      have hne : d ≠ 0 := hd.2.ne_zero
      have hle : d.natAbs ≤ X := hd.1
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      omega
    have hnat : hS_fin.toFinset.card ≤ 2 * X := by
      calc hS_fin.toFinset.card
          ≤ (Finset.Icc (-(X : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (X : ℤ)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc (-(X : ℤ)) (-1)).card + (Finset.Icc (1 : ℤ) (X : ℤ)).card := Finset.card_union_le _ _
        _ ≤ 2 * X := by simp only [Int.card_Icc]; omega
    exact_mod_cast hnat
  let Sneg : Finset ℤ := hS_fin.toFinset.filter fun d => d < 0
  let Spos : Finset ℤ := hS_fin.toFinset.filter fun d => ¬ d < 0
  have hpart : (∑ d ∈ hS_fin.toFinset, ((val d - 1 : ℕ) : ℝ)) =
      (∑ d ∈ Sneg, ((val d - 1 : ℕ) : ℝ)) + (∑ d ∈ Spos, ((val d - 1 : ℕ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not hS_fin.toFinset (fun d => d < 0) _).symm
  let F : ℤ → Set (Set (ℤ × ℤ × ℤ × ℤ)) := fun d =>
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧ cubicIrred f ∧ cubicDisc f = -27 * fundDisc d}
  have hF_disj : ∀ d₁ d₂ : ℤ, d₁ ≠ d₂ → Disjoint (F d₁) (F d₂) := by
    intro d₁ d₂ hne
    rw [Set.disjoint_left]
    rintro O ⟨f₁, rfl, _, hdisc₁⟩ ⟨f₂, hO, _, hdisc₂⟩
    have hmem : f₁ ∈ cubicOrbit f₂ := by
      have : f₁ ∈ cubicOrbit f₁ := mem_cubicOrbit_self f₁
      rwa [hO] at this
    have hd : cubicDisc f₂ = cubicDisc f₁ := cubicDisc_eq_of_equiv hmem
    have hfd : fundDisc d₁ = fundDisc d₂ := by linarith
    exact hne (fundDisc_injective hfd)
  have hpt_alg : ∀ d ∈ hS_fin.toFinset, (F d).Finite → val d - 1 ≤ 2 * (F d).ncard := by
    intro d hd hFd
    have hsq : Squarefree d := ((Set.Finite.mem_toFinset hS_fin).mp hd).2
    dsimp only [val]
    split_ifs with hirr
    · letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hirr⟩
      obtain ⟨φ, hmap, hfiber⟩ := hAlg d hsq hirr
      exact card_torsion_sub_one_le_two_mul_ncard (F d) hFd φ hmap hfiber
    · omega
  obtain ⟨hTpos_fin, hTpos_card⟩ := hPos (108 * X) (by omega)
  let Tpos : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧ cubicIrred f ∧
        0 < cubicDisc f ∧ cubicDisc f ≤ ((108 * X : ℕ) : ℤ)}
  have hSneg_bound : (∑ d ∈ Sneg, ((val d - 1 : ℕ) : ℝ)) ≤ 216 * C₂' * (X : ℝ) := by
    have hsub : ∀ d ∈ Sneg, F d ⊆ Tpos := by
      intro d hd O ⟨f, hO, hirr, hdisc⟩
      obtain ⟨hdS, hdlt⟩ := Finset.mem_filter.mp hd
      have hle : d.natAbs ≤ X := ((Set.Finite.mem_toFinset hS_fin).mp hdS).1
      have hfd_neg : fundDisc d < 0 := by dsimp only [fundDisc]; split_ifs <;> omega
      have hfd_ge : -(4 * (X : ℤ)) ≤ fundDisc d := by dsimp only [fundDisc]; split_ifs <;> omega
      refine ⟨f, hO, hirr, by omega, by push_cast; omega⟩
    have hnat : (∑ d ∈ Sneg, (val d - 1)) ≤ 2 * Tpos.ncard := by
      calc (∑ d ∈ Sneg, (val d - 1))
          ≤ ∑ d ∈ Sneg, (2 * (F d).ncard) :=
            Finset.sum_le_sum fun d hd =>
              hpt_alg d (Finset.mem_filter.mp hd).1 (hTpos_fin.subset (hsub d hd))
        _ = 2 * ∑ d ∈ Sneg, (F d).ncard := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * Tpos.ncard := Nat.mul_le_mul_left 2
            (sum_ncard_disjoint_le Sneg F Tpos hTpos_fin hsub fun a _ b _ hab => hF_disj a b hab)
    have hR : (∑ d ∈ Sneg, ((val d - 1 : ℕ) : ℝ)) ≤ 2 * (Tpos.ncard : ℝ) := by
      exact_mod_cast hnat
    have hC2_le : C₂ ≤ C₂' := le_max_left C₂ 0
    have hTpos_le : (Tpos.ncard : ℝ) ≤ C₂' * ((108 * X : ℕ) : ℝ) :=
      hTpos_card.trans (mul_le_mul_of_nonneg_right hC2_le (Nat.cast_nonneg _))
    push_cast at hTpos_le
    linarith
  obtain ⟨hTneg_fin, hTneg_card⟩ := hNeg (108 * X) (by omega)
  let Tneg : Set (Set (ℤ × ℤ × ℤ × ℤ)) :=
    {O : Set (ℤ × ℤ × ℤ × ℤ) |
      ∃ f : ℤ × ℤ × ℤ × ℤ, O = cubicOrbit f ∧ cubicIrred f ∧
        -((108 * X : ℕ) : ℤ) ≤ cubicDisc f ∧ cubicDisc f < 0}
  have hSpos_bound : (∑ d ∈ Spos, ((val d - 1 : ℕ) : ℝ)) ≤ 216 * C₃' * (X : ℝ) := by
    have hsub : ∀ d ∈ Spos, F d ⊆ Tneg := by
      intro d hd O ⟨f, hO, hirr, hdisc⟩
      obtain ⟨hdS, hdnotlt⟩ := Finset.mem_filter.mp hd
      have hd_mem := (Set.Finite.mem_toFinset hS_fin).mp hdS
      have hne : d ≠ 0 := hd_mem.2.ne_zero
      have hle : d.natAbs ≤ X := hd_mem.1
      have hdgt : 0 < d := by omega
      have hfd_pos : 0 < fundDisc d := by dsimp only [fundDisc]; split_ifs <;> omega
      have hfd_le : fundDisc d ≤ 4 * (X : ℤ) := by dsimp only [fundDisc]; split_ifs <;> omega
      refine ⟨f, hO, hirr, by push_cast; omega, by omega⟩
    have hnat : (∑ d ∈ Spos, (val d - 1)) ≤ 2 * Tneg.ncard := by
      calc (∑ d ∈ Spos, (val d - 1))
          ≤ ∑ d ∈ Spos, (2 * (F d).ncard) :=
            Finset.sum_le_sum fun d hd =>
              hpt_alg d (Finset.mem_filter.mp hd).1 (hTneg_fin.subset (hsub d hd))
        _ = 2 * ∑ d ∈ Spos, (F d).ncard := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * Tneg.ncard := Nat.mul_le_mul_left 2
            (sum_ncard_disjoint_le Spos F Tneg hTneg_fin hsub fun a _ b _ hab => hF_disj a b hab)
    have hR : (∑ d ∈ Spos, ((val d - 1 : ℕ) : ℝ)) ≤ 2 * (Tneg.ncard : ℝ) := by
      exact_mod_cast hnat
    have hC3_le : C₃ ≤ C₃' := le_max_left C₃ 0
    have hTneg_le : (Tneg.ncard : ℝ) ≤ C₃' * ((108 * X : ℕ) : ℝ) :=
      hTneg_card.trans (mul_le_mul_of_nonneg_right hC3_le (Nat.cast_nonneg _))
    push_cast at hTneg_le
    linarith
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H3_R2
