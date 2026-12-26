import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Energy-increment reduction of Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1

This reduction splits the Leng-Sah-Sawhney structured factor approximation into:
- H1: Existence of a bounded-complexity structured dictionary (part, val) with
  correlation scale eta > 0 that detects large Gowers U^(k-1) norm and admits
  simultaneous long arithmetic progression partitions for any m <= 1 / eta^2 factors.
- H2: Abstract L^2 energy increment (weak Koopman-von Neumann regularity), showing
  that iterating correlation steps produces a conditional expectation measurable
  with respect to at most floor(1 / eta^2) dictionary elements.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- Structured inverse-Gowers dictionary with joint long AP partitions for families
of size at most 1 / eta^2. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → ∀ θ β : ℝ, 0 < θ → 0 < β →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (A : Finset ℕ), 3 ≤ N → 0 < A.card → A ⊆ Icc 1 N →
      let S := Icc 1 N
      let δ := (A.card : ℝ) / N
      let loss := C * (1 + Real.log ((N : ℝ) / A.card)) ^ D
      let f (x : ℕ) : ℝ := if x ∈ A then 1 else 0
      let L := 2 ^ k * N + 1
      let r := k - 1
      let ap (p : ℕ × ℕ × ℕ) := (range p.2.2).image (fun i => p.1 + i * p.2.1)
      Real.exp (Real.exp loss) < (N : ℝ) →
      ∃ (part : ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℝ) (η : ℝ), 0 < η ∧
        (∀ e, ∀ x ∈ S, |val e x| ≤ 1) ∧
        (∀ e, ∀ x ∈ S, ∀ y ∈ S, part e x = part e y → val e x = val e y) ∧
        (∀ g : ℕ → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → (∀ x ∉ S, g x = 0) →
          (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
            (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ k)
            ≤ θ * δ ^ (k * 2 ^ r) ∨
          ∃ e : ℕ, η * (N : ℝ) ≤ |∑ x ∈ S, (f x - g x) * val e x|) ∧
        (∀ (m : ℕ) (es : Fin m → ℕ), (m : ℝ) * η ^ 2 ≤ 1 →
          ∃ P : Finset (ℕ × ℕ × ℕ),
            (P : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint ap ∧ P.biUnion ap ⊆ S ∧
            ((S \ P.biUnion ap).card : ℝ) ≤ β * δ ^ (k + 1) * N ∧
            ∀ p ∈ P, 0 < p.2.1 ∧ (N : ℝ) ^ Real.exp (-loss) ≤ (p.2.2 : ℝ) ∧
              ∀ j : Fin m, ∀ x ∈ ap p, ∀ y ∈ ap p, part (es j) x = part (es j) y)

/-- Abstract L^2 energy increment: any finite set S and bounded function f admitting
bounded partition-measurable correlations of size eta * |S| outside Good has a
conditional expectation g in Good measurable over at most 1 / eta^2 partitions. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℝ) (part : ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (η : ℝ) (Good : (ℕ → ℝ) → Prop),
    S.Nonempty → (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) → 0 < η →
    (∀ e, ∀ x ∈ S, |val e x| ≤ 1) →
    (∀ e, ∀ x ∈ S, ∀ y ∈ S, part e x = part e y → val e x = val e y) →
    (∀ g : ℕ → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → (∀ x ∉ S, g x = 0) →
      (∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =
        ∑ x ∈ S.filter (fun x => g x ∈ V), g x) →
      Good g ∨ ∃ e : ℕ, η * (S.card : ℝ) ≤ |∑ x ∈ S, (f x - g x) * val e x|) →
    ∃ (m : ℕ) (es : Fin m → ℕ) (g : ℕ → ℝ),
      (m : ℝ) * η ^ 2 ≤ 1 ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∉ S, g x = 0) ∧
      (∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =
        ∑ x ∈ S.filter (fun x => g x ∈ V), g x) ∧
      (∀ x ∈ S, ∀ y ∈ S, (∀ j : Fin m, part (es j) x = part (es j) y) → g x = g y) ∧
      Good g

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1.H1 := by
  intro hdict hinc k hk θ β hθ hβ
  obtain ⟨C, hC, D, hspec⟩ := hdict k hk θ β hθ hβ
  refine ⟨C, hC, D, ?_⟩
  intro N A hN hA hsub S δ loss f L r ap hlarge
  obtain ⟨part, val, η, hη, hval_bd, hval_const, hinv, hpart⟩ :=
    hspec N A hN hA hsub hlarge
  have hS_ne : S.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hS_card : (S.card : ℝ) = (N : ℝ) := by simp [S]
  have hf_bd : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x _
    dsimp [f]
    split_ifs <;> norm_num
  let Good (g : ℕ → ℝ) : Prop :=
    (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
      (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ k)
      ≤ θ * δ ^ (k * 2 ^ r)
  have hstep : ∀ g : ℕ → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → (∀ x ∉ S, g x = 0) →
      (∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =
        ∑ x ∈ S.filter (fun x => g x ∈ V), g x) →
      Good g ∨ ∃ e : ℕ, η * (S.card : ℝ) ≤ |∑ x ∈ S, (f x - g x) * val e x| := by
    intro g hg_bd hg_zero _
    rw [hS_card]
    exact hinv g hg_bd hg_zero
  obtain ⟨m, es, g, hm, hg_bd, hg_zero, hg_mass, hg_const, hg_good⟩ :=
    hinc S f part val η Good hS_ne hf_bd hη hval_bd hval_const hstep
  obtain ⟨P, hP_disj, hP_sub, hP_bad, hP_piece⟩ := hpart m es hm
  refine ⟨g, P, hg_bd, hg_zero, hg_mass, hP_disj, hP_sub, hP_bad, ?_, hg_good⟩
  intro p hp
  obtain ⟨hd, hlen, hconst_p⟩ := hP_piece p hp
  refine ⟨hd, hlen, ?_⟩
  intro x hx y hy
  have hxS : x ∈ S := hP_sub (mem_biUnion.mpr ⟨p, hp, hx⟩)
  have hyS : y ∈ S := hP_sub (mem_biUnion.mpr ⟨p, hp, hy⟩)
  exact hg_const x hxS y hyS (fun j => hconst_p j x hx y hy)

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1
