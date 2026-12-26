import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1:
Two-step Cauchy-Schwarz bound controlling the correlation of h(x) * h(x + a) against any
family R(a, x) by the 4-fold additive-quadruple energy of R on H'.
-/

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1

open Finset
open scoped Classical

private theorem norm_sq_ofReal_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem reindex_pair {N a1 a2 : ℕ} (ha1 : a1 ∈ Icc 1 (N - 1))
    (h : ℕ → ℝ) (hhsupp : ∀ x ∉ Icc 1 N, h x = 0) (F : ℕ → ℂ) :
    ∑ x ∈ Icc 1 N, ((h (x + a1) * h (x + a2) : ℝ) : ℂ) * F x =
      ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N,
        if a1 < y ∧ y + a2 = z + a1 then ((h y * h z : ℝ) : ℂ) * F (y - a1) else 0 := by
  have ha1_ge : 1 ≤ a1 := (mem_Icc.mp ha1).1
  let S1 : Finset ℕ := (Icc 1 N).filter (fun x => x + a1 ∈ Icc 1 N ∧ x + a2 ∈ Icc 1 N)
  let S2 : Finset (ℕ × ℕ) := (Icc 1 N ×ˢ Icc 1 N).filter (fun p => a1 < p.1 ∧ p.1 + a2 = p.2 + a1)
  have hlhs : ∑ x ∈ Icc 1 N, ((h (x + a1) * h (x + a2) : ℝ) : ℂ) * F x =
      ∑ x ∈ S1, ((h (x + a1) * h (x + a2) : ℝ) : ℂ) * F x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hcond
    · rfl
    · have hor : x + a1 ∉ Icc 1 N ∨ x + a2 ∉ Icc 1 N := not_and_or.mp hcond
      rcases hor with h1 | h2
      · simp [hhsupp _ h1]
      · simp [hhsupp _ h2]
  have hrhs : ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N,
        (if a1 < y ∧ y + a2 = z + a1 then ((h y * h z : ℝ) : ℂ) * F (y - a1) else 0) =
      ∑ p ∈ S2, ((h p.1 * h p.2 : ℝ) : ℂ) * F (p.1 - a1) := by
    rw [← Finset.sum_product', Finset.sum_filter]
  rw [hlhs, hrhs]
  refine Finset.sum_nbij (fun x => (x + a1, x + a2)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxI, hx1, hx2⟩ := mem_filter.mp hx
    have hxge1 : 1 ≤ x := (mem_Icc.mp hxI).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx1, hx2⟩, ?_, ?_⟩
    · omega
    · omega
  · intro x1 _ x2 _ heq
    have h1 : x1 + a1 = x2 + a1 := congrArg Prod.fst heq
    omega
  · intro p hp
    obtain ⟨hpI, hlt, heq⟩ := mem_filter.mp hp
    obtain ⟨hyI, hzI⟩ := mem_product.mp hpI
    have hy_le : p.1 ≤ N := (mem_Icc.mp hyI).2
    refine ⟨p.1 - a1, ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · have : p.1 - a1 + a1 = p.1 := by omega
        rw [this]; exact hyI
      · have : p.1 - a1 + a2 = p.2 := by omega
        rw [this]; exact hzI
    · ext
      · dsimp; omega
      · dsimp; omega
  · intro x _
    simp

private theorem reindex_quad {N a1 a2 a3 a4 : ℕ}
    (ha1 : a1 ∈ Icc 1 (N - 1)) (ha2 : a2 ∈ Icc 1 (N - 1))
    (ha3 : a3 ∈ Icc 1 (N - 1)) (ha4 : a4 ∈ Icc 1 (N - 1)) (G : ℕ → ℂ) :
    (∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N,
      if (a1 < y ∧ y + a2 = z + a1) ∧ (a3 < y ∧ y + a4 = z + a3) then G y else 0) =
    if a1 + a4 = a2 + a3 then ∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)), G y else 0 := by
  have ha1_ge : 1 ≤ a1 := (mem_Icc.mp ha1).1
  have ha2_ge : 1 ≤ a2 := (mem_Icc.mp ha2).1
  have ha3_ge : 1 ≤ a3 := (mem_Icc.mp ha3).1
  have ha4_ge : 1 ≤ a4 := (mem_Icc.mp ha4).1
  split_ifs with hq
  · have hinner : ∀ y ∈ Icc 1 N,
        (∑ z ∈ Icc 1 N,
          if (a1 < y ∧ y + a2 = z + a1) ∧ (a3 < y ∧ y + a4 = z + a3) then G y else 0) =
        if y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)) then G y else 0 := by
      intro y hy
      have hy_ge : 1 ≤ y := (mem_Icc.mp hy).1
      have hy_le : y ≤ N := (mem_Icc.mp hy).2
      split_ifs with hygood
      · obtain ⟨hlo, hhi⟩ := mem_Icc.mp hygood
        have hz_mem : y + a2 - a1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (y + a2 - a1)]
        · rw [if_pos]
          omega
        · intro z _ hzne
          rw [if_neg]
          intro hcond
          exact hzne (by omega)
        · intro hnot; exact (hnot hz_mem).elim
      · apply Finset.sum_eq_zero
        intro z hz
        have hz_le : z ≤ N := (mem_Icc.mp hz).2
        rw [if_neg]
        intro hcond
        apply hygood
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_Icc]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
  · apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg]
    intro hcond
    exact hq (by omega)

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1

open Finset OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro N h H' R w hN hhbd hhsupp hHsub hwbd
  let T : ℕ → ℂ := fun x => ∑ a ∈ H', w a * ((h (x + a) : ℝ) : ℂ) * R a x
  have hS_eq : ∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * R a x =
      ∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x := by
    calc ∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * R a x
        = ∑ a ∈ H', ∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * (w a * ((h (x + a) : ℝ) : ℂ) * R a x) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by push_cast; ring
      _ = ∑ x ∈ Icc 1 N, ∑ a ∈ H', ((h x : ℝ) : ℂ) * (w a * ((h (x + a) : ℝ) : ℂ) * R a x) :=
          Finset.sum_comm
      _ = ∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hCS1 : ‖∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x‖ ^ 2 ≤
      (N : ℝ) * ∑ x ∈ Icc 1 N, ‖T x‖ ^ 2 := by
    have htri : ‖∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x‖ ≤
        ∑ x ∈ Icc 1 N, |h x| * ‖T x‖ := by
      calc ‖∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x‖
          ≤ ∑ x ∈ Icc 1 N, ‖((h x : ℝ) : ℂ) * T x‖ := norm_sum_le _ _
        _ = ∑ x ∈ Icc 1 N, |h x| * ‖T x‖ := by
            refine Finset.sum_congr rfl fun x _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsq1 : ‖∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x‖ ^ 2 ≤
        (∑ x ∈ Icc 1 N, |h x| * ‖T x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 N) (fun x => |h x|) (fun x => ‖T x‖)
    have hh2 : ∑ x ∈ Icc 1 N, |h x| ^ 2 ≤ (N : ℝ) := by
      calc ∑ x ∈ Icc 1 N, |h x| ^ 2 ≤ ∑ _x ∈ Icc 1 N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 := hhbd x
            nlinarith [abs_nonneg (h x)]
        _ = (N : ℝ) := by simp
    exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right hh2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  let B : ℕ → ℕ → ℂ := fun y z =>
    ∑ a1 ∈ H', ∑ a2 ∈ H',
      if a1 < y ∧ y + a2 = z + a1 then
        w a1 * starRingEnd ℂ (w a2) * R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1))
      else 0
  have hT2_eq : ((∑ x ∈ Icc 1 N, ‖T x‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ((h y * h z : ℝ) : ℂ) * B y z := by
    have hstep1 : ((∑ x ∈ Icc 1 N, ‖T x‖ ^ 2 : ℝ) : ℂ) =
        ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ x ∈ Icc 1 N,
          ((h (x + a1) * h (x + a2) : ℝ) : ℂ) *
            (w a1 * starRingEnd ℂ (w a2) * R a1 x * starRingEnd ℂ (R a2 x)) := by
      rw [Complex.ofReal_sum]
      have hexp : ∀ x, ((‖T x‖ ^ 2 : ℝ) : ℂ) =
          ∑ a1 ∈ H', ∑ a2 ∈ H',
            ((h (x + a1) * h (x + a2) : ℝ) : ℂ) *
              (w a1 * starRingEnd ℂ (w a2) * R a1 x * starRingEnd ℂ (R a2 x)) := by
        intro x
        rw [norm_sq_ofReal_eq_mul_star]
        dsimp [T]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        simp only [map_mul, Complex.conj_ofReal]
        push_cast
        ring
      calc ∑ x ∈ Icc 1 N, ((‖T x‖ ^ 2 : ℝ) : ℂ)
          = ∑ x ∈ Icc 1 N, ∑ a1 ∈ H', ∑ a2 ∈ H',
              ((h (x + a1) * h (x + a2) : ℝ) : ℂ) *
                (w a1 * starRingEnd ℂ (w a2) * R a1 x * starRingEnd ℂ (R a2 x)) :=
            Finset.sum_congr rfl fun x _ => hexp x
        _ = ∑ a1 ∈ H', ∑ x ∈ Icc 1 N, ∑ a2 ∈ H',
              ((h (x + a1) * h (x + a2) : ℝ) : ℂ) *
                (w a1 * starRingEnd ℂ (w a2) * R a1 x * starRingEnd ℂ (R a2 x)) := Finset.sum_comm
        _ = ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ x ∈ Icc 1 N,
              ((h (x + a1) * h (x + a2) : ℝ) : ℂ) *
                (w a1 * starRingEnd ℂ (w a2) * R a1 x * starRingEnd ℂ (R a2 x)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hstep1]
    have hstep2 : ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ x ∈ Icc 1 N,
          ((h (x + a1) * h (x + a2) : ℝ) : ℂ) *
            (w a1 * starRingEnd ℂ (w a2) * R a1 x * starRingEnd ℂ (R a2 x)) =
        ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N,
          if a1 < y ∧ y + a2 = z + a1 then
            ((h y * h z : ℝ) : ℂ) *
              (w a1 * starRingEnd ℂ (w a2) * R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)))
          else 0 := by
      refine Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun a2 _ => ?_
      exact reindex_pair (hHsub ha1) h hhsupp
        (fun x => w a1 * starRingEnd ℂ (w a2) * R a1 x * starRingEnd ℂ (R a2 x))
    rw [hstep2]
    calc ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N,
          (if a1 < y ∧ y + a2 = z + a1 then
            ((h y * h z : ℝ) : ℂ) *
              (w a1 * starRingEnd ℂ (w a2) * R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)))
          else 0)
        = ∑ a1 ∈ H', ∑ y ∈ Icc 1 N, ∑ a2 ∈ H', ∑ z ∈ Icc 1 N,
          (if a1 < y ∧ y + a2 = z + a1 then
            ((h y * h z : ℝ) : ℂ) *
              (w a1 * starRingEnd ℂ (w a2) * R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)))
          else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y ∈ Icc 1 N, ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ z ∈ Icc 1 N,
          (if a1 < y ∧ y + a2 = z + a1 then
            ((h y * h z : ℝ) : ℂ) *
              (w a1 * starRingEnd ℂ (w a2) * R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)))
          else 0) := Finset.sum_comm
      _ = ∑ y ∈ Icc 1 N, ∑ a1 ∈ H', ∑ z ∈ Icc 1 N, ∑ a2 ∈ H',
          (if a1 < y ∧ y + a2 = z + a1 then
            ((h y * h z : ℝ) : ℂ) *
              (w a1 * starRingEnd ℂ (w a2) * R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)))
          else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ a1 ∈ H', ∑ a2 ∈ H',
          (if a1 < y ∧ y + a2 = z + a1 then
            ((h y * h z : ℝ) : ℂ) *
              (w a1 * starRingEnd ℂ (w a2) * R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)))
          else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ((h y * h z : ℝ) : ℂ) * B y z := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          dsimp [B]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          split_ifs <;> simp
  have hCS2 : (∑ x ∈ Icc 1 N, ‖T x‖ ^ 2) ^ 2 ≤
      (N : ℝ) ^ 2 * ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ‖B y z‖ ^ 2 := by
    have hnonneg : 0 ≤ ∑ x ∈ Icc 1 N, ‖T x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm : ∑ x ∈ Icc 1 N, ‖T x‖ ^ 2 =
        ‖∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ((h p.1 * h p.2 : ℝ) : ℂ) * B p.1 p.2‖ := by
      have h1 := congrArg norm hT2_eq
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg, ← Finset.sum_product'] at h1
      exact h1
    rw [hnorm]
    have htri : ‖∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ((h p.1 * h p.2 : ℝ) : ℂ) * B p.1 p.2‖ ≤
        ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, |h p.1 * h p.2| * ‖B p.1 p.2‖ := by
      calc _ ≤ ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ‖((h p.1 * h p.2 : ℝ) : ℂ) * B p.1 p.2‖ := norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun p _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsq2 : ‖∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ((h p.1 * h p.2 : ℝ) : ℂ) * B p.1 p.2‖ ^ 2 ≤
        (∑ p ∈ Icc 1 N ×ˢ Icc 1 N, |h p.1 * h p.2| * ‖B p.1 p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 N ×ˢ Icc 1 N)
      (fun p => |h p.1 * h p.2|) (fun p => ‖B p.1 p.2‖)
    have hh2 : ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, |h p.1 * h p.2| ^ 2 ≤ (N : ℝ) ^ 2 := by
      calc ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, |h p.1 * h p.2| ^ 2
          ≤ ∑ _p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h1' : |h p.1 * h p.2| ≤ 1 := by
              rw [abs_mul]
              calc |h p.1| * |h p.2| ≤ 1 * 1 :=
                    mul_le_mul (hhbd p.1) (hhbd p.2) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            nlinarith [abs_nonneg (h p.1 * h p.2)]
        _ = (N : ℝ) ^ 2 := by simp [sq]
    have hprod_sum : ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, ‖B p.1 p.2‖ ^ 2 =
        ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ‖B y z‖ ^ 2 :=
      Finset.sum_product' (Icc 1 N) (Icc 1 N) (fun y z => ‖B y z‖ ^ 2)
    rw [hprod_sum] at hcs
    exact hsq2.trans (hcs.trans (mul_le_mul_of_nonneg_right hh2
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hB2_eq : ((∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ‖B y z‖ ^ 2 : ℝ) : ℂ) =
      ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H',
        (w a1 * starRingEnd ℂ (w a2) * starRingEnd ℂ (w a3) * w a4) *
          (if a1 + a4 = a2 + a3 then
            ∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
              R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)) *
              starRingEnd ℂ (R a3 (y - a3)) * R a4 (y - a3)
          else 0) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    have hexp : ∀ y z, ((‖B y z‖ ^ 2 : ℝ) : ℂ) =
        ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H',
          if (a1 < y ∧ y + a2 = z + a1) ∧ (a3 < y ∧ y + a4 = z + a3) then
            (w a1 * starRingEnd ℂ (w a2) * starRingEnd ℂ (w a3) * w a4) *
              (R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)) *
                starRingEnd ℂ (R a3 (y - a3)) * R a4 (y - a3))
          else 0 := by
      intro y z
      rw [norm_sq_ofReal_eq_mul_star]
      dsimp [B]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a3 _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a4 _ => ?_
      by_cases h1 : a1 < y ∧ y + a2 = z + a1 <;> by_cases h2 : a3 < y ∧ y + a4 = z + a3
      · simp only [h1, h2, and_self, ↓reduceIte, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hswap : ∀ F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ,
        ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H', F y z a1 a2 a3 a4 =
        ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H', ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, F y z a1 a2 a3 a4 := by
      intro F
      calc ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H', F y z a1 a2 a3 a4
          = ∑ y ∈ Icc 1 N, ∑ a1 ∈ H', ∑ z ∈ Icc 1 N, ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H', F y z a1 a2 a3 a4 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1 ∈ H', ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H', F y z a1 a2 a3 a4 :=
            Finset.sum_comm
        _ = ∑ a1 ∈ H', ∑ y ∈ Icc 1 N, ∑ a2 ∈ H', ∑ z ∈ Icc 1 N, ∑ a3 ∈ H', ∑ a4 ∈ H', F y z a1 a2 a3 a4 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ a3 ∈ H', ∑ a4 ∈ H', F y z a1 a2 a3 a4 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ y ∈ Icc 1 N, ∑ a3 ∈ H', ∑ z ∈ Icc 1 N, ∑ a4 ∈ H', F y z a1 a2 a3 a4 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ a4 ∈ H', F y z a1 a2 a3 a4 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ y ∈ Icc 1 N, ∑ a4 ∈ H', ∑ z ∈ Icc 1 N, F y z a1 a2 a3 a4 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H', ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, F y z a1 a2 a3 a4 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ((‖B y z‖ ^ 2 : ℝ) : ℂ)
        = ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H',
            if (a1 < y ∧ y + a2 = z + a1) ∧ (a3 < y ∧ y + a4 = z + a3) then
              (w a1 * starRingEnd ℂ (w a2) * starRingEnd ℂ (w a3) * w a4) *
                (R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)) *
                  starRingEnd ℂ (R a3 (y - a3)) * R a4 (y - a3))
            else 0 := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => hexp y z
      _ = ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H', ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N,
            if (a1 < y ∧ y + a2 = z + a1) ∧ (a3 < y ∧ y + a4 = z + a3) then
              (w a1 * starRingEnd ℂ (w a2) * starRingEnd ℂ (w a3) * w a4) *
                (R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)) *
                  starRingEnd ℂ (R a3 (y - a3)) * R a4 (y - a3))
            else 0 := hswap _
      _ = _ := by
          refine Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun a2 ha2 =>
            Finset.sum_congr rfl fun a3 ha3 => Finset.sum_congr rfl fun a4 ha4 => ?_
          rw [reindex_quad (hHsub ha1) (hHsub ha2) (hHsub ha3) (hHsub ha4)]
          split_ifs
          · rw [Finset.mul_sum]
          · simp
  have hB2_le : ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ‖B y z‖ ^ 2 ≤
      ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H',
        if a1 + a4 = a2 + a3 then
          ‖∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
            R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)) *
            starRingEnd ℂ (R a3 (y - a3)) * R a4 (y - a3)‖
        else 0 := by
    have hnonneg : 0 ≤ ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ‖B y z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm := congrArg norm hB2_eq
    rw [Complex.norm_real, Real.norm_of_nonneg hnonneg] at hnorm
    rw [hnorm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 ha1 => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a2 ha2 => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a3 ha3 => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a4 ha4 => ?_)
    rw [norm_mul]
    have hw4 : ‖w a1 * starRingEnd ℂ (w a2) * starRingEnd ℂ (w a3) * w a4‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      have h12 : ‖w a1‖ * ‖w a2‖ ≤ 1 := by
        calc ‖w a1‖ * ‖w a2‖ ≤ 1 * 1 := mul_le_mul (hwbd a1 ha1) (hwbd a2 ha2) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h123 : ‖w a1‖ * ‖w a2‖ * ‖w a3‖ ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul h12 (hwbd a3 ha3) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc _ ≤ 1 * 1 := mul_le_mul h123 (hwbd a4 ha4) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    split_ifs
    · calc _ ≤ 1 * ‖∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
              R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)) *
              starRingEnd ℂ (R a3 (y - a3)) * R a4 (y - a3)‖ :=
            mul_le_mul_of_nonneg_right hw4 (norm_nonneg _)
        _ = _ := one_mul _
    · simp
  rw [hS_eq]
  have hpow4 : ‖∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x‖ ^ 4 =
      (‖∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x‖ ^ 2) ^ 2 := by ring
  rw [hpow4]
  calc (‖∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * T x‖ ^ 2) ^ 2
      ≤ ((N : ℝ) * ∑ x ∈ Icc 1 N, ‖T x‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hCS1 2
    _ = (N : ℝ) ^ 2 * (∑ x ∈ Icc 1 N, ‖T x‖ ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ‖B y z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hCS2 (sq_nonneg _)
    _ = (N : ℝ) ^ 4 * ∑ y ∈ Icc 1 N, ∑ z ∈ Icc 1 N, ‖B y z‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB2_le (by positivity)
