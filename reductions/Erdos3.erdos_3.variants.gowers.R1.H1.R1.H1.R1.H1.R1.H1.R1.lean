import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Block-unitriangular nilsequence reduction of
Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H1.

This reduction separates the continuous quasipolynomial Gowers inverse dictionary into:
- H1: Quasipolynomial inverse theorem for Gowers U^r(ZMod L) into block-unitriangular
  nilsequences of step r - 1.
- H2: Simultaneous long arithmetic progression partitioning for m block-unitriangular
  nilsequences of step s.
- H3: Finite L-infinity net extraction for any bounded family of real functions on a
  finite set S.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- Quasipolynomial inverse theorem for Gowers U^r(ZMod L) into step-(r - 1)
block-unitriangular nilsequences on G_{r-1, b} / Gamma_{r-1, b}. -/
def H1 : Prop := ∀ r : ℕ, 4 ≤ r →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (ε : ℝ) (h : ℕ → ℝ), 3 ≤ N → 0 < ε → ε ≤ 1 →
      (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
      let L := 2 ^ (r + 1) * N + 1
      let u := 1 + Real.log (1 / ε)
      let s := r - 1
      let b := ⌊C * u ^ D⌋₊ + 1
      let M := Real.exp (C * u ^ D)
      let η := Real.exp (-(C * u ^ D))
      let IsUnitri (A : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ) : Prop :=
        (∀ i j : Fin (s + 1), ∀ p q : Fin b, j < i → A (i, p) (j, q) = 0) ∧
        (∀ i : Fin (s + 1), ∀ p q : Fin b, A (i, p) (i, q) = if p = q then 1 else 0)
      let IsNil (φ : ℕ → ℝ) : Prop :=
        ∃ (g : ℕ → Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ)
          (F : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ → ℝ),
          (∀ n, IsUnitri (g n)) ∧
          (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
            ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
              ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
          (∀ X, IsUnitri X → |F X| ≤ 1) ∧
          (∀ X γ, IsUnitri X → IsUnitri γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) →
            F (X * γ) = F X) ∧
          (∀ X E, IsUnitri X → IsUnitri E →
            ∀ δ : ℝ, 0 ≤ δ → (∀ u v, |(E - 1) u v| ≤ δ) → |F (E * X) - F X| ≤ M * δ) ∧
          ∀ n : ℕ, φ n = F (g n)
      ε ^ (2 ^ r) <
        (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
          h (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ (r + 1)) →
      ∃ φ : ℕ → ℝ, IsNil φ ∧ η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * φ x|

/-- Simultaneous long arithmetic progression partition for m step-s block-unitriangular
nilsequences on G_{s, b} / Gamma_{s, b}. -/
def H2 : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N m b : ℕ) (M ρ γ : ℝ) (φ : Fin m → ℕ → ℝ),
      3 ≤ N → 1 ≤ m → 1 ≤ b → 1 ≤ M → 0 < ρ → ρ ≤ 1 → 0 < γ → γ ≤ 1 →
      let IsUnitri (A : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ) : Prop :=
        (∀ i j : Fin (s + 1), ∀ p q : Fin b, j < i → A (i, p) (j, q) = 0) ∧
        (∀ i : Fin (s + 1), ∀ p q : Fin b, A (i, p) (i, q) = if p = q then 1 else 0)
      let IsNil (ψ : ℕ → ℝ) : Prop :=
        ∃ (g : ℕ → Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ)
          (F : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ → ℝ),
          (∀ n, IsUnitri (g n)) ∧
          (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
            ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
              ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
          (∀ X, IsUnitri X → |F X| ≤ 1) ∧
          (∀ X γ, IsUnitri X → IsUnitri γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) →
            F (X * γ) = F X) ∧
          (∀ X E, IsUnitri X → IsUnitri E →
            ∀ δ : ℝ, 0 ≤ δ → (∀ u v, |(E - 1) u v| ≤ δ) → |F (E * X) - F X| ≤ M * δ) ∧
          ∀ n : ℕ, ψ n = F (g n)
      (∀ j : Fin m, IsNil (φ j)) →
      let K := (m : ℝ) * (b : ℝ) *
        (1 + Real.log M + Real.log (1 / ρ) + Real.log (1 / γ))
      let ap (p : ℕ × ℕ × ℕ) := (range p.2.2).image (fun i => p.1 + i * p.2.1)
      C * K ^ D < Real.log (N : ℝ) →
      ∃ P : Finset (ℕ × ℕ × ℕ),
        (P : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint ap ∧ P.biUnion ap ⊆ Icc 1 N ∧
        ((Icc 1 N \ P.biUnion ap).card : ℝ) ≤ γ * (N : ℝ) ∧
        ∀ p ∈ P, 0 < p.2.1 ∧ (N : ℝ) ^ (C * K ^ D)⁻¹ ≤ (p.2.2 : ℝ) ∧
          ∀ j : Fin m, ∀ x ∈ ap p, ∀ y ∈ ap p, |φ j x - φ j y| < ρ

/-- Finite L-infinity net extraction for any nonempty bounded family of real functions on a
finite set S. -/
def H3 : Prop := ∀ (S : Finset ℕ) (Dict : (ℕ → ℝ) → Prop) (η : ℝ),
  0 < η → (∃ φ, Dict φ) → (∀ φ, Dict φ → ∀ x ∈ S, |φ x| ≤ 1) →
  ∃ ψ : ℕ → ℕ → ℝ,
    (∀ e : ℕ, Dict (ψ e)) ∧
    ∀ φ : ℕ → ℝ, Dict φ → ∃ e : ℕ, ∀ x ∈ S, |φ x - ψ e x| ≤ η

section

private theorem gowers_sum_congr {L1 L2 r : ℕ} [NeZero L1] [NeZero L2] (hL : L1 = L2)
    (h : ℕ → ℝ) :
    (∑ x : ZMod L1, ∑ t : Fin r → ZMod L1, ∏ ω : Fin r → Bool,
      h (x + ∑ i : Fin r, if ω i then t i else 0).val) =
    (∑ x : ZMod L2, ∑ t : Fin r → ZMod L2, ∏ ω : Fin r → Bool,
      h (x + ∑ i : Fin r, if ω i then t i else 0).val) := by
  subst hL
  rfl

private theorem gowers_avg_le_one (k L : ℕ) [NeZero L] (hk : 5 ≤ k) (hL : 0 < L)
    (h : ℕ → ℝ) (hh : ∀ x, |h x| ≤ 1) :
    let r := k - 1
    (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      h (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ k) ≤ 1 := by
  intro r
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLk_pos : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hLpos k
  rw [div_le_one hLk_pos]
  have hterm : ∀ (x : ZMod L) (t : Fin r → ZMod L),
      (∏ ω : Fin r → Bool, h (x + ∑ i : Fin r, if ω i then t i else 0).val) ≤ 1 := by
    intro x t
    calc ∏ ω : Fin r → Bool, h (x + ∑ i : Fin r, if ω i then t i else 0).val
        ≤ |∏ ω : Fin r → Bool, h (x + ∑ i : Fin r, if ω i then t i else 0).val| := le_abs_self _
      _ = ∏ ω : Fin r → Bool, |h (x + ∑ i : Fin r, if ω i then t i else 0).val| := by
          rw [Finset.abs_prod]
      _ ≤ ∏ _ω : Fin r → Bool, (1 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hh _)
      _ = 1 := by simp
  calc ∑ x : ZMod L, ∑ t : Fin r → ZMod L,
          ∏ ω : Fin r → Bool, h (x + ∑ i : Fin r, if ω i then t i else 0).val
      ≤ ∑ _x : ZMod L, ∑ _t : Fin r → ZMod L, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun t _ => hterm x t
    _ = ((Fintype.card (ZMod L) : ℝ) * (Fintype.card (Fin r → ZMod L) : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (L : ℝ) * (L : ℝ) ^ r := by
        simp [ZMod.card, Fintype.card_fin]
    _ = (L : ℝ) ^ (r + 1) := by rw [pow_succ']
    _ = (L : ℝ) ^ k := by
        have hrk : r + 1 = k := by omega
        rw [hrk]

private theorem full_interval_ap (N : ℕ) (hN : 3 ≤ N) (loss : ℝ) (hloss : 0 ≤ loss) :
    let S := Icc 1 N
    let ap (p : ℕ × ℕ × ℕ) := (range p.2.2).image (fun i => p.1 + i * p.2.1)
    let P : Finset (ℕ × ℕ × ℕ) := {(1, 1, N)}
    (P : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint ap ∧ P.biUnion ap ⊆ S ∧
    S \ P.biUnion ap = ∅ ∧
    ∀ p ∈ P, 0 < p.2.1 ∧ (N : ℝ) ^ Real.exp (-loss) ≤ (p.2.2 : ℝ) := by
  intro S ap P
  have hap : ap (1, 1, N) = S := by
    ext x
    simp only [ap, S, mem_image, mem_range, mem_Icc, mul_one]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨hx1, hxN⟩; exact ⟨x - 1, by omega, by omega⟩
  have hbi : P.biUnion ap = S := by simp [P, hap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P]
  · rw [hbi]
  · rw [hbi]; exact sdiff_self
  · intro p hp
    have hp_eq : p = (1, 1, N) := mem_singleton.mp hp
    subst hp_eq
    refine ⟨Nat.zero_lt_one, ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hexp : Real.exp (-loss) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc (N : ℝ) ^ Real.exp (-loss)
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)

private theorem real_le_exp (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

private theorem twelve_le_exp_three : (12 : ℝ) ≤ Real.exp 3 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  linarith

private theorem bound_CKD {k D1 D2 D m : ℕ} {β δ u E P1 C2 : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hu1 : 1 ≤ u) (hE : 0 < E) (hP1 : 0 < P1) (hC2 : 0 < C2)
    (hD1 : D1 ≤ D) (hDge1 : 1 ≤ D) (hlogδ : Real.log (1 / δ) ≤ u)
    (hE_le : E ≤ P1 * u ^ D1) (_hm1 : 1 ≤ m)
    (hm : (m : ℝ) * (Real.exp (-E) / 3) ^ 2 ≤ 1) :
    let η := Real.exp (-E) / 3
    let b := ⌊E⌋₊ + 1
    let M := Real.exp E
    let ρ := min (η / 4) (β * δ ^ (k + 1) * η ^ 3 / 8)
    let γ' := min ((β / 2) * δ ^ (k + 1)) 1
    let K := (m : ℝ) * (b : ℝ) *
      (1 + Real.log M + Real.log (1 / ρ) + Real.log (1 / γ'))
    let B1 := max (Real.log (216 / β)) 0
    let B2 := max (Real.log (2 / β)) 0
    let AK := 8 + B1 + B2 + 2 * ((k : ℝ) + 1) + 7 * P1
    let C := max (Real.log C2) 0 + (D2 : ℝ) * AK + 1
    C2 * K ^ D2 ≤ Real.exp (C * u ^ D) := by
  intro η b M ρ γ' K B1 B2 AK C
  have hB1 : 0 ≤ B1 := le_max_right _ _
  have hB2 : 0 ≤ B2 := le_max_right _ _
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le1 : η ≤ 1 := by
    have : Real.exp (-E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [η]; linarith
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le1 : ρ ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hγ'_pos : 0 < γ' := lt_min (by positivity) zero_lt_one
  have hγ'_le1 : γ' ≤ 1 := min_le_right _ _
  have hM1 : 1 ≤ M := Real.one_le_exp hE.le
  have h12 : (12 : ℝ) ≤ Real.exp 3 := twelve_le_exp_three
  have hm_le : (m : ℝ) ≤ Real.exp (3 + 2 * E) := by
    have hηsq : η ^ 2 = (9 * Real.exp (2 * E))⁻¹ := by
      dsimp [η]
      rw [div_pow, mul_inv]
      have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
      have hexp : Real.exp (-E) ^ 2 = (Real.exp (2 * E))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; push_cast; ring
      rw [h9, hexp, div_eq_mul_inv, mul_comm]
    have h9pos : (0 : ℝ) < 9 * Real.exp (2 * E) := by positivity
    have h1 : (m : ℝ) ≤ 9 * Real.exp (2 * E) := by
      rw [hηsq, ← div_eq_mul_inv] at hm
      exact (div_le_one h9pos).mp hm
    calc (m : ℝ) ≤ 9 * Real.exp (2 * E) := h1
      _ ≤ Real.exp 3 * Real.exp (2 * E) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (3 + 2 * E) := (Real.exp_add _ _).symm
  have hb_le : (b : ℝ) ≤ Real.exp (1 + E) := by
    have h1 : (b : ℝ) ≤ 1 + E := by
      dsimp [b]
      push_cast
      linarith [Nat.floor_le hE.le]
    exact h1.trans (real_le_exp (1 + E))
  have hδk : (1 / δ) ^ (k + 1) ≤ Real.exp (((k : ℝ) + 1) * u) := by
    have h1 : (1 / δ) ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log (1 / δ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      push_cast; ring_nf
    rw [h1]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hlogδ (by positivity)
  have hlog_inv_ρ : Real.log (1 / ρ) ≤ 3 + B1 + ((k : ℝ) + 1) * u + 3 * E := by
    have hρ1 : Real.exp (-(3 + E)) ≤ η / 4 := by
      have hη4 : η / 4 = Real.exp (-E) / 12 := by dsimp [η]; ring
      rw [hη4, neg_add, Real.exp_add, Real.exp_neg, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h12) (Real.exp_pos _).le
    have hρ2 : Real.exp (-(B1 + ((k : ℝ) + 1) * u + 3 * E)) ≤ β * δ ^ (k + 1) * η ^ 3 / 8 := by
      have h216 : 216 / β ≤ Real.exp B1 := by
        calc 216 / β = Real.exp (Real.log (216 / β)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp B1 := Real.exp_le_exp.mpr (le_max_left _ _)
      have hinv_bd : (216 / β) * (1 / δ) ^ (k + 1) * Real.exp (3 * E) ≤
          Real.exp (B1 + ((k : ℝ) + 1) * u + 3 * E) := by
        rw [Real.exp_add, Real.exp_add]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h216 hδk (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hrew : β * δ ^ (k + 1) * η ^ 3 / 8 =
          ((216 / β) * (1 / δ) ^ (k + 1) * Real.exp (3 * E))⁻¹ := by
        dsimp [η]
        have hexp : Real.exp (-E) ^ 3 = (Real.exp (3 * E))⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; push_cast; ring
        rw [div_pow, hexp]
        have h33 : (3 : ℝ) ^ 3 = 27 := by norm_num
        rw [h33, one_div, inv_pow, mul_inv, mul_inv, inv_div, inv_inv]
        ring
      rw [hrew, Real.exp_neg]
      exact inv_anti₀ (by positivity) hinv_bd
    have hρ_ge : Real.exp (-(3 + B1 + ((k : ℝ) + 1) * u + 3 * E)) ≤ ρ := by
      dsimp [ρ]
      apply le_min
      · refine (Real.exp_le_exp.mpr ?_).trans hρ1
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [hB1, hu1, hE]
      · refine (Real.exp_le_exp.mpr ?_).trans hρ2
        linarith
    have h1ρ : 1 / ρ ≤ Real.exp (3 + B1 + ((k : ℝ) + 1) * u + 3 * E) := by
      rw [one_div]
      calc ρ⁻¹ ≤ (Real.exp (-(3 + B1 + ((k : ℝ) + 1) * u + 3 * E)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) hρ_ge
        _ = Real.exp (3 + B1 + ((k : ℝ) + 1) * u + 3 * E) := by
            rw [Real.exp_neg, inv_inv]
    calc Real.log (1 / ρ)
        ≤ Real.log (Real.exp (3 + B1 + ((k : ℝ) + 1) * u + 3 * E)) :=
          Real.log_le_log (by positivity) h1ρ
      _ = 3 + B1 + ((k : ℝ) + 1) * u + 3 * E := Real.log_exp _
  have hlog_inv_γ' : Real.log (1 / γ') ≤ B2 + ((k : ℝ) + 1) * u := by
    have hγ'_ge : Real.exp (-(B2 + ((k : ℝ) + 1) * u)) ≤ γ' := by
      dsimp [γ']
      apply le_min
      · have h2β : 2 / β ≤ Real.exp B2 := by
          calc 2 / β = Real.exp (Real.log (2 / β)) := (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp B2 := Real.exp_le_exp.mpr (le_max_left _ _)
        have hprod : (2 / β) * (1 / δ) ^ (k + 1) ≤ Real.exp (B2 + ((k : ℝ) + 1) * u) := by
          rw [Real.exp_add]
          exact mul_le_mul h2β hδk (by positivity) (Real.exp_pos _).le
        have hrew : (β / 2) * δ ^ (k + 1) = ((2 / β) * (1 / δ) ^ (k + 1))⁻¹ := by
          rw [one_div, inv_pow, mul_inv, inv_div, inv_inv]
        rw [hrew, Real.exp_neg]
        exact inv_anti₀ (by positivity) hprod
      · exact Real.exp_le_one_iff.mpr (by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith [hB2, hu1])
    have h1γ' : 1 / γ' ≤ Real.exp (B2 + ((k : ℝ) + 1) * u) := by
      rw [one_div]
      calc γ'⁻¹ ≤ (Real.exp (-(B2 + ((k : ℝ) + 1) * u)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) hγ'_ge
        _ = Real.exp (B2 + ((k : ℝ) + 1) * u) := by
            rw [Real.exp_neg, inv_inv]
    calc Real.log (1 / γ')
        ≤ Real.log (Real.exp (B2 + ((k : ℝ) + 1) * u)) :=
          Real.log_le_log (by positivity) h1γ'
      _ = B2 + ((k : ℝ) + 1) * u := Real.log_exp _
  have hlogM : Real.log M = E := Real.log_exp E
  have hsum_le : 1 + Real.log M + Real.log (1 / ρ) + Real.log (1 / γ') ≤
      4 + B1 + B2 + 2 * ((k : ℝ) + 1) * u + 4 * E := by
    rw [hlogM]; linarith
  have hsum_exp : 1 + Real.log M + Real.log (1 / ρ) + Real.log (1 / γ') ≤
      Real.exp (4 + B1 + B2 + 2 * ((k : ℝ) + 1) * u + 4 * E) :=
    hsum_le.trans (real_le_exp _)
  have hsum_nonneg : 0 ≤ 1 + Real.log M + Real.log (1 / ρ) + Real.log (1 / γ') := by
    have h1 : 0 ≤ Real.log M := Real.log_nonneg hM1
    have h2 : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ_pos).mpr hρ_le1)
    have h3 : 0 ≤ Real.log (1 / γ') := Real.log_nonneg ((one_le_div hγ'_pos).mpr hγ'_le1)
    linarith
  have hK_exp1 : K ≤ Real.exp (8 + B1 + B2 + 2 * ((k : ℝ) + 1) * u + 7 * E) := by
    dsimp [K]
    have hmb : (m : ℝ) * (b : ℝ) ≤ Real.exp (3 + 2 * E) * Real.exp (1 + E) :=
      mul_le_mul hm_le hb_le (Nat.cast_nonneg b) (Real.exp_pos _).le
    have hall : (m : ℝ) * (b : ℝ) * (1 + Real.log M + Real.log (1 / ρ) + Real.log (1 / γ')) ≤
        (Real.exp (3 + 2 * E) * Real.exp (1 + E)) *
          Real.exp (4 + B1 + B2 + 2 * ((k : ℝ) + 1) * u + 4 * E) :=
      mul_le_mul hmb hsum_exp hsum_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    refine hall.trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hu_le_uD : u ≤ u ^ D := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ D := pow_le_pow_right₀ hu1 hDge1
  have huD1_le_uD : u ^ D1 ≤ u ^ D := pow_le_pow_right₀ hu1 hD1
  have h1_le_uD : (1 : ℝ) ≤ u ^ D := one_le_pow₀ hu1
  have hexp_K : 8 + B1 + B2 + 2 * ((k : ℝ) + 1) * u + 7 * E ≤ AK * u ^ D := by
    have hE_uD : E ≤ P1 * u ^ D := hE_le.trans (mul_le_mul_of_nonneg_left huD1_le_uD hP1.le)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    dsimp [AK]
    nlinarith [h1_le_uD, hu_le_uD, hE_uD, hB1, hB2]
  have hK_exp2 : K ≤ Real.exp (AK * u ^ D) :=
    hK_exp1.trans (Real.exp_le_exp.mpr hexp_K)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg b)) hsum_nonneg
  have hC2_exp : C2 ≤ Real.exp (max (Real.log C2) 0) := by
    calc C2 = Real.exp (Real.log C2) := (Real.exp_log hC2).symm
      _ ≤ Real.exp (max (Real.log C2) 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have hKD2 : K ^ D2 ≤ Real.exp ((D2 : ℝ) * (AK * u ^ D)) := by
    calc K ^ D2 ≤ (Real.exp (AK * u ^ D)) ^ D2 := pow_le_pow_left₀ hK_nonneg hK_exp2 D2
      _ = Real.exp ((D2 : ℝ) * (AK * u ^ D)) := (Real.exp_nat_mul _ D2).symm
  calc C2 * K ^ D2
      ≤ Real.exp (max (Real.log C2) 0) * Real.exp ((D2 : ℝ) * (AK * u ^ D)) :=
        mul_le_mul hC2_exp hKD2 (pow_nonneg hK_nonneg D2) (Real.exp_pos _).le
    _ = Real.exp (max (Real.log C2) 0 + (D2 : ℝ) * (AK * u ^ D)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * u ^ D) := by
        apply Real.exp_le_exp.mpr
        dsimp [C]
        have hm0 : 0 ≤ max (Real.log C2) 0 := le_max_right _ _
        nlinarith [h1_le_uD]

end

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hinv hap hnet k hk θ β hθ hβ
  let r : ℕ := k - 1
  let s : ℕ := r - 1
  have hr4 : 4 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  obtain ⟨C1, hC1, D1, hinv_spec⟩ := hinv r hr4
  obtain ⟨C2, hC2, D2, hap_spec⟩ := hap s hs1
  let D : ℕ := max D1 1
  have hD1 : D1 ≤ D := le_max_left _ _
  have hDge1 : 1 ≤ D := le_max_right _ _
  let α : ℝ := 1 + max (Real.log (1 / θ)) 0 + (k : ℝ)
  have hα1 : 1 ≤ α := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm0 : 0 ≤ max (Real.log (1 / θ)) 0 := le_max_right _ _
    dsimp [α]
    linarith
  let P1 : ℝ := C1 * α ^ D1
  have hP1 : 0 < P1 := mul_pos hC1 (pow_pos (by linarith) _)
  let B1 : ℝ := max (Real.log (216 / β)) 0
  let B2 : ℝ := max (Real.log (2 / β)) 0
  let AK : ℝ := 8 + B1 + B2 + 2 * ((k : ℝ) + 1) + 7 * P1
  have hAK : 0 < AK := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hB1 : 0 ≤ B1 := le_max_right _ _
    have hB2 : 0 ≤ B2 := le_max_right _ _
    dsimp [AK]
    linarith
  let C : ℝ := max (Real.log C2) 0 + (D2 : ℝ) * AK + 1
  have hC : 0 < C := by
    have hm0 : 0 ≤ max (Real.log C2) 0 := le_max_right _ _
    have hd0 : (0 : ℝ) ≤ (D2 : ℝ) := Nat.cast_nonneg D2
    have hprod : 0 ≤ (D2 : ℝ) * AK := mul_nonneg hd0 hAK.le
    dsimp [C]
    linarith
  refine ⟨C, hC, D, ?_⟩
  intro N A hN hApos hsub S δ loss f L r' ap hlarge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hAreal : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  have hAcard_le : A.card ≤ N := by simpa [S] using card_le_card hsub
  have hAreal_le : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAcard_le
  have hδpos : 0 < δ := div_pos hAreal hNpos
  have hNdivA_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAreal).mpr hAreal_le
  have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) / (A.card : ℝ)) := Real.log_nonneg hNdivA_ge1
  let u : ℝ := 1 + Real.log ((N : ℝ) / (A.card : ℝ))
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have hloss_pos : 0 < loss := mul_pos hC (pow_pos (by linarith) D)
  have hS_card : (S.card : ℝ) = (N : ℝ) := by simp [S]
  have hLpos : 0 < L := by dsimp [L]; positivity
  have : NeZero L := ⟨Nat.ne_of_gt hLpos⟩
  by_cases htriv : 1 ≤ θ * δ ^ (k * 2 ^ r')
  · refine ⟨fun _ _ => 0, 1, zero_lt_one, fun _ _ _ => by norm_num, ?_, ?_⟩
    · intro g hg_bd _
      left
      have hfg_bd : ∀ x, |(f - g) x| ≤ 1 := by
        intro x
        have hf01 : 0 ≤ f x ∧ f x ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
        change |f x - g x| ≤ 1
        rw [abs_le]
        constructor <;> linarith [(hg_bd x).1, (hg_bd x).2, hf01.1, hf01.2]
      exact (gowers_avg_le_one k L hk hLpos (f - g) hfg_bd).trans htriv
    · intro m es _ ρ
      obtain ⟨hdisj, hPsub, hPsdiff, hPprop⟩ := full_interval_ap N hN loss hloss_pos.le
      refine ⟨{(1, 1, N)}, hdisj, hPsub, ?_, ?_⟩
      · rw [hPsdiff, card_empty, Nat.cast_zero]
        positivity
      · intro p hp
        obtain ⟨hd, hlen⟩ := hPprop p hp
        refine ⟨hd, hlen, fun j x _ y _ => ?_⟩
        simp only [sub_self, abs_zero]
        dsimp [ρ]
        exact lt_min (by positivity) (by positivity)
  push Not at htriv
  have hthresh_pos : 0 < θ * δ ^ (k * 2 ^ r) := by positivity
  let ε : ℝ := (θ * δ ^ (k * 2 ^ r)) ^ ((2 ^ r : ℝ)⁻¹)
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hthresh_pos _
  have hε_le1 : ε ≤ 1 := by
    dsimp [ε]
    exact Real.rpow_le_one hthresh_pos.le htriv.le (by positivity)
  have hε_pow : ε ^ (2 ^ r) = θ * δ ^ (k * 2 ^ r) := by
    dsimp [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hthresh_pos.le]
    have hmul : ((2 ^ r : ℝ)⁻¹) * ((2 ^ r : ℕ) : ℝ) = 1 := by
      push_cast
      exact inv_mul_cancel₀ (ne_of_gt h2r_pos)
    rw [hmul, Real.rpow_one]
  let uε : ℝ := 1 + Real.log (1 / ε)
  have hlog_inv_δ : Real.log (1 / δ) = Real.log ((N : ℝ) / (A.card : ℝ)) := by
    dsimp [δ]
    rw [one_div_div]
  have hlog_inv_ε : Real.log (1 / ε) ≤
      max (Real.log (1 / θ)) 0 + (k : ℝ) * Real.log ((N : ℝ) / (A.card : ℝ)) := by
    have h1 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have h2 : Real.log ε = ((2 ^ r : ℝ)⁻¹) * Real.log (θ * δ ^ (k * 2 ^ r)) := by
      dsimp [ε]; exact Real.log_rpow hthresh_pos _
    have h3 : Real.log (θ * δ ^ (k * 2 ^ r)) =
        Real.log θ + (k * 2 ^ r : ℕ) * Real.log δ := by
      rw [Real.log_mul hθ.ne' (pow_ne_zero _ hδpos.ne'), Real.log_pow]
    have h4 : -Real.log θ = Real.log (1 / θ) := by rw [one_div, Real.log_inv]
    have h5 : -Real.log δ = Real.log ((N : ℝ) / (A.card : ℝ)) := by
      rw [← hlog_inv_δ, one_div, Real.log_inv]
    have h6 : Real.log (1 / ε) =
        ((2 ^ r : ℝ)⁻¹) * Real.log (1 / θ) + (k : ℝ) * Real.log ((N : ℝ) / (A.card : ℝ)) := by
      rw [h1, h2, h3]
      push_cast
      have hne : (2 ^ r : ℝ) ≠ 0 := ne_of_gt h2r_pos
      calc -((2 ^ r : ℝ)⁻¹ * (Real.log θ + (k : ℝ) * (2 ^ r : ℝ) * Real.log δ))
          = (2 ^ r : ℝ)⁻¹ * (-Real.log θ) +
              ((2 ^ r : ℝ)⁻¹ * (2 ^ r : ℝ)) * ((k : ℝ) * (-Real.log δ)) := by ring
        _ = (2 ^ r : ℝ)⁻¹ * Real.log (1 / θ) +
              1 * ((k : ℝ) * Real.log ((N : ℝ) / (A.card : ℝ))) := by
            rw [h4, h5, inv_mul_cancel₀ hne]
        _ = _ := by ring
    rw [h6]
    have hinv_le1 : ((2 ^ r : ℝ)⁻¹) ≤ 1 := by
      have h2r_ge1 : (1 : ℝ) ≤ (2 ^ r : ℝ) := by
        exact_mod_cast (Nat.one_le_pow r 2 (by omega))
      exact inv_le_one_of_one_le₀ h2r_ge1
    have hterm1 : ((2 ^ r : ℝ)⁻¹) * Real.log (1 / θ) ≤ max (Real.log (1 / θ)) 0 := by
      calc ((2 ^ r : ℝ)⁻¹) * Real.log (1 / θ)
          ≤ ((2 ^ r : ℝ)⁻¹) * max (Real.log (1 / θ)) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ ≤ 1 * max (Real.log (1 / θ)) 0 :=
            mul_le_mul_of_nonneg_right hinv_le1 (le_max_right _ _)
        _ = max (Real.log (1 / θ)) 0 := one_mul _
    linarith
  have huε_ge1 : 1 ≤ uε := by
    have : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le1
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg this
    dsimp [uε]; linarith
  have huε_le : uε ≤ α * u := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm0 : 0 ≤ max (Real.log (1 / θ)) 0 := le_max_right _ _
    dsimp [uε, α, u]
    nlinarith [hlog_inv_ε, hlog_nonneg]
  let E : ℝ := C1 * uε ^ D1
  have hE_pos : 0 < E := mul_pos hC1 (pow_pos (by linarith) D1)
  have hE_le : E ≤ P1 * u ^ D1 := by
    dsimp [E, P1]
    have hpow : uε ^ D1 ≤ (α * u) ^ D1 := pow_le_pow_left₀ (by linarith) huε_le D1
    rw [mul_pow] at hpow
    calc C1 * uε ^ D1 ≤ C1 * (α ^ D1 * u ^ D1) := mul_le_mul_of_nonneg_left hpow hC1.le
      _ = C1 * α ^ D1 * u ^ D1 := by ring
  let b : ℕ := ⌊E⌋₊ + 1
  let M : ℝ := Real.exp E
  let η1 : ℝ := Real.exp (-E)
  let η : ℝ := η1 / 3
  have hb1 : 1 ≤ b := by omega
  have hM1 : 1 ≤ M := Real.one_le_exp hE_pos.le
  have hη_pos : 0 < η := by dsimp [η, η1]; positivity
  have hη_le1 : η ≤ 1 := by
    have : η1 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [η]; linarith
  let IsUnitri (A : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ) : Prop :=
    (∀ i j : Fin (s + 1), ∀ p q : Fin b, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i : Fin (s + 1), ∀ p q : Fin b, A (i, p) (i, q) = if p = q then 1 else 0)
  let IsNil (φ : ℕ → ℝ) : Prop :=
    ∃ (g : ℕ → Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ)
      (F : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ → ℝ),
      (∀ n, IsUnitri (g n)) ∧
      (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
        ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
          ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
      (∀ X, IsUnitri X → |F X| ≤ 1) ∧
      (∀ X γ, IsUnitri X → IsUnitri γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) →
        F (X * γ) = F X) ∧
      (∀ X E', IsUnitri X → IsUnitri E' →
        ∀ δ' : ℝ, 0 ≤ δ' → (∀ u v, |(E' - 1) u v| ≤ δ') → |F (E' * X) - F X| ≤ M * δ') ∧
      ∀ n : ℕ, φ n = F (g n)
  have hzero_nil : IsNil (fun _ => 0) := by
    refine ⟨fun _ => 1, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      refine ⟨fun i j p q hji => ?_, fun i p q => by simp [Matrix.one_apply]⟩
      have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
      simp [hne]
    · intro i j hij p q
      refine ⟨0, by simp, fun _ => ?_⟩
      have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hij (congrArg Prod.fst h)
      simp [hne]
    · intro _ _; norm_num
    · intro _ _ _ _ _; rfl
    · intro _ _ _ _ δ' hδ' _; simpa using mul_nonneg (by linarith : (0 : ℝ) ≤ M) hδ'
    · intro _; rfl
  have hnil_bd : ∀ φ, IsNil φ → ∀ x ∈ S, |φ x| ≤ 1 := by
    rintro φ ⟨g, F, hg, _, hF_bd, _, _, hEq⟩ x _
    rw [hEq x]
    exact hF_bd (g x) (hg x)
  obtain ⟨ψ, hψ_dict, hψ_net⟩ := hnet S IsNil η hη_pos ⟨fun _ => 0, hzero_nil⟩ hnil_bd
  refine ⟨ψ, η, hη_pos, fun e x hx => hnil_bd (ψ e) (hψ_dict e) x hx, ?_, ?_⟩
  · intro g hg_bd hg_zero
    by_cases hsmall :
        (∑ x : ZMod L, ∑ t : Fin r' → ZMod L, ∏ ω : Fin r' → Bool,
          (f - g) (x + ∑ i : Fin r', if ω i then t i else 0).val) / ((L : ℝ) ^ k)
          ≤ θ * δ ^ (k * 2 ^ r')
    · exact Or.inl hsmall
    · right
      push Not at hsmall
      have hfg_bd : ∀ x, |(f - g) x| ≤ 1 := by
        intro x
        have hf01 : 0 ≤ f x ∧ f x ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
        change |f x - g x| ≤ 1
        rw [abs_le]
        constructor <;> linarith [(hg_bd x).1, (hg_bd x).2, hf01.1, hf01.2]
      have hfg_zero : ∀ x ∉ S, (f - g) x = 0 := by
        intro x hx
        have hf0 : f x = 0 := by
          dsimp [f]
          rw [if_neg (fun hxA => hx (hsub hxA))]
        change f x - g x = 0
        rw [hf0, hg_zero x hx, sub_zero]
      have hL_eq : L = 2 ^ (r + 1) * N + 1 := by
        have hrk : r + 1 = k := by omega
        dsimp [L]; rw [hrk]
      have hk_eq : k = r + 1 := by omega
      have hsum_eq :
          (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
            (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) =
          (∑ x : ZMod (2 ^ (r + 1) * N + 1), ∑ t : Fin r → ZMod (2 ^ (r + 1) * N + 1),
            ∏ ω : Fin r → Bool,
              (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) :=
        gowers_sum_congr hL_eq (f - g)
      have hgt : ε ^ (2 ^ r) <
          (∑ x : ZMod (2 ^ (r + 1) * N + 1), ∑ t : Fin r → ZMod (2 ^ (r + 1) * N + 1),
            ∏ ω : Fin r → Bool,
              (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) /
            (((2 ^ (r + 1) * N + 1 : ℕ) : ℝ) ^ (r + 1)) := by
        rw [hε_pow, ← hsum_eq, ← hL_eq, ← hk_eq]
        exact hsmall
      obtain ⟨φ, hφ_nil, hφ_corr⟩ := hinv_spec N ε (f - g) hN hε_pos hε_le1 hfg_bd hfg_zero hgt
      obtain ⟨e, he_close⟩ := hψ_net φ hφ_nil
      refine ⟨e, ?_⟩
      have hdiff : |∑ x ∈ S, (f x - g x) * φ x - ∑ x ∈ S, (f x - g x) * ψ e x| ≤ η * (N : ℝ) := by
        rw [← sum_sub_distrib]
        calc |∑ x ∈ S, ((f x - g x) * φ x - (f x - g x) * ψ e x)|
            ≤ ∑ x ∈ S, |(f x - g x) * φ x - (f x - g x) * ψ e x| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ S, η := by
              refine sum_le_sum fun x hx => ?_
              rw [← mul_sub, abs_mul]
              calc |f x - g x| * |φ x - ψ e x|
                  ≤ 1 * η := mul_le_mul (hfg_bd x) (he_close x hx) (abs_nonneg _) zero_le_one
                _ = η := one_mul η
          _ = η * (N : ℝ) := by rw [sum_const, nsmul_eq_mul, hS_card, mul_comm]
      have htri := abs_sub_abs_le_abs_sub (∑ x ∈ S, (f x - g x) * φ x)
        (∑ x ∈ S, (f x - g x) * ψ e x)
      have hφ_corr' : 3 * η * (N : ℝ) ≤ |∑ x ∈ S, (f x - g x) * φ x| := by
        have h3η : 3 * η = η1 := by dsimp [η]; ring
        rw [h3η]
        exact hφ_corr
      linarith
  · intro m es hm ρ
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨hdisj, hPsub, hPsdiff, hPprop⟩ := full_interval_ap N hN loss hloss_pos.le
      refine ⟨{(1, 1, N)}, hdisj, hPsub, ?_, ?_⟩
      · rw [hPsdiff, card_empty, Nat.cast_zero]
        positivity
      · intro p hp
        obtain ⟨hd, hlen⟩ := hPprop p hp
        exact ⟨hd, hlen, fun j => Fin.elim0 j⟩
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hρ_pos : 0 < ρ :=
      lt_min (div_pos hη_pos (by norm_num))
        (div_pos (mul_pos (mul_pos hβ (pow_pos hδpos (k + 1))) (pow_pos hη_pos 3)) (by norm_num))
    have hρ_le1 : ρ ≤ 1 := (min_le_left _ _).trans (by linarith)
    let γ' : ℝ := min ((β / 2) * δ ^ (k + 1)) 1
    have hγ'_pos : 0 < γ' :=
      lt_min (mul_pos (div_pos hβ (by norm_num)) (pow_pos hδpos (k + 1))) zero_lt_one
    have hγ'_le1 : γ' ≤ 1 := min_le_right _ _
    let K : ℝ := (m : ℝ) * (b : ℝ) *
      (1 + Real.log M + Real.log (1 / ρ) + Real.log (1 / γ'))
    have hlogδ_le_u : Real.log (1 / δ) ≤ u := by
      rw [hlog_inv_δ]; dsimp [u]; linarith
    have hK_bound : C2 * K ^ D2 ≤ Real.exp loss :=
      bound_CKD (k := k) hβ hδpos hu1 hE_pos hP1 hC2 hD1 hDge1 hlogδ_le_u hE_le hm1 hm
    have hK_ge1 : 1 ≤ K := by
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      have h1 : 0 ≤ Real.log M := Real.log_nonneg hM1
      have h2 : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ_pos).mpr hρ_le1)
      have h3 : 0 ≤ Real.log (1 / γ') := Real.log_nonneg ((one_le_div hγ'_pos).mpr hγ'_le1)
      have hmb : (1 : ℝ) ≤ (m : ℝ) * (b : ℝ) := one_le_mul_of_one_le_of_one_le hm1r hb1r
      have hsum : (1 : ℝ) ≤ 1 + Real.log M + Real.log (1 / ρ) + Real.log (1 / γ') := by linarith
      exact one_le_mul_of_one_le_of_one_le hmb hsum
    have hCKD_pos : 0 < C2 * K ^ D2 :=
      mul_pos hC2 (pow_pos (lt_of_lt_of_le zero_lt_one hK_ge1) D2)
    have hCKD_lt_logN : C2 * K ^ D2 < Real.log (N : ℝ) := by
      have h1 : Real.exp loss < Real.log (N : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hlarge
        rwa [Real.log_exp] at this
      exact hK_bound.trans_lt h1
    obtain ⟨P, hPdisj, hPsub, hPbad, hPprop⟩ :=
      hap_spec N m b M ρ γ' (fun j => ψ (es j)) hN hm1 hb1 hM1 hρ_pos hρ_le1 hγ'_pos hγ'_le1
        (fun j => hψ_dict (es j)) hCKD_lt_logN
    refine ⟨P, hPdisj, hPsub, ?_, ?_⟩
    · calc ((S \ P.biUnion ap).card : ℝ) ≤ γ' * (N : ℝ) := hPbad
        _ ≤ ((β / 2) * δ ^ (k + 1)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hNpos.le
        _ = (β / 2) * δ ^ (k + 1) * (N : ℝ) := by ring
    · intro p hp
      obtain ⟨hd, hlen, hosc⟩ := hPprop p hp
      refine ⟨hd, ?_, hosc⟩
      have hexp_le : Real.exp (-loss) ≤ (C2 * K ^ D2)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hCKD_pos hK_bound
      exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp_le).trans hlen

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1
