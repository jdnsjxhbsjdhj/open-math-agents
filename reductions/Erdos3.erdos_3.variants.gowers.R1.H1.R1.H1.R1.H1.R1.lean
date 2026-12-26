import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Boundary-regular discretization reduction of Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1

This reduction removes all discretization and boundary-regularity bookkeeping from
the Leng-Sah-Sawhney structured inverse theorem:
- H1: Pure continuous quasipolynomial Gowers U^(k-1) inverse dictionary together with
  simultaneous small-oscillation long arithmetic progression partitions.
- H2: Boundary-regular bucket discretization of any bounded real function on a finite set S,
  bounding the union of crossing pieces by (4 * rho / w) * |S|.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- Pure continuous inverse-Gowers dictionary together with simultaneous small-oscillation
long arithmetic progression partitions. -/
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
      ∃ (ψ : ℕ → ℕ → ℝ) (η : ℝ), 0 < η ∧
        (∀ e, ∀ x ∈ S, |ψ e x| ≤ 1) ∧
        (∀ g : ℕ → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → (∀ x ∉ S, g x = 0) →
          (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
            (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ k)
            ≤ θ * δ ^ (k * 2 ^ r) ∨
          ∃ e : ℕ, 2 * η * (N : ℝ) ≤ |∑ x ∈ S, (f x - g x) * ψ e x|) ∧
        (∀ (m : ℕ) (es : Fin m → ℕ), (m : ℝ) * η ^ 2 ≤ 1 →
          let ρ := min (η / 4) (β * δ ^ (k + 1) * η ^ 3 / 8)
          ∃ P : Finset (ℕ × ℕ × ℕ),
            (P : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint ap ∧ P.biUnion ap ⊆ S ∧
            ((S \ P.biUnion ap).card : ℝ) ≤ (β / 2) * δ ^ (k + 1) * N ∧
            ∀ p ∈ P, 0 < p.2.1 ∧ (N : ℝ) ^ Real.exp (-loss) ≤ (p.2.2 : ℝ) ∧
              ∀ j : Fin m, ∀ x ∈ ap p, ∀ y ∈ ap p, |ψ (es j) x - ψ (es j) y| < ρ)

/-- Boundary-regular bucket discretization: any bounded real function on a finite set S
admits a w-accurate discrete approximation whose crossing-piece bad set has size at most
(4 * rho / w) * |S|. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (ψ : ℕ → ℝ) (w ρ : ℝ),
    (∀ x ∈ S, |ψ x| ≤ 1) → 0 < w → 0 < ρ → 4 * ρ ≤ w →
    ∃ (part : ℕ → ℕ) (val : ℕ → ℝ) (Bad : Finset ℕ),
      (∀ x ∈ S, |val x| ≤ 1 ∧ |val x - ψ x| ≤ w) ∧
      (∀ x ∈ S, ∀ y ∈ S, part x = part y → val x = val y) ∧
      Bad ⊆ S ∧ (Bad.card : ℝ) ≤ (4 * ρ / w) * (S.card : ℝ) ∧
      ∀ T : Finset ℕ, T ⊆ S →
        (∀ x ∈ T, ∀ y ∈ T, |ψ x - ψ y| < ρ) →
        (∃ x ∈ T, ∃ y ∈ T, part x ≠ part y) →
        T ⊆ Bad

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1.H1 := by
  intro hcont hdisc k hk θ β hθ hβ
  obtain ⟨C, hC, D, hspec⟩ := hcont k hk θ β hθ hβ
  refine ⟨C, hC, D, ?_⟩
  intro N A hN hA hsub S δ loss f L r ap hlarge
  obtain ⟨ψ, η, hη, hψ_bd, hinv, hosc⟩ := hspec N A hN hA hsub hlarge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
  have hδpos : 0 < δ := div_pos hApos hNpos
  have hS_card : (S.card : ℝ) = (N : ℝ) := by simp [S]
  let ρ : ℝ := min (η / 4) (β * δ ^ (k + 1) * η ^ 3 / 8)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have h4ρ_le : 4 * ρ ≤ η := by
    have h1 : ρ ≤ η / 4 := min_le_left _ _
    linarith
  have h4ρ_div : 4 * ρ / η ≤ (β / 2) * δ ^ (k + 1) * η ^ 2 := by
    have h2 : ρ ≤ β * δ ^ (k + 1) * η ^ 3 / 8 := min_le_right _ _
    rw [div_le_iff₀ hη]
    linarith
  have hchoice : ∀ e : ℕ,
      ∃ (p : ℕ → ℕ) (v : ℕ → ℝ) (B : Finset ℕ),
        (∀ x ∈ S, |v x| ≤ 1 ∧ |v x - ψ e x| ≤ η) ∧
        (∀ x ∈ S, ∀ y ∈ S, p x = p y → v x = v y) ∧
        B ⊆ S ∧ (B.card : ℝ) ≤ (4 * ρ / η) * (S.card : ℝ) ∧
        ∀ T : Finset ℕ, T ⊆ S →
          (∀ x ∈ T, ∀ y ∈ T, |ψ e x - ψ e y| < ρ) →
          (∃ x ∈ T, ∃ y ∈ T, p x ≠ p y) →
          T ⊆ B :=
    fun e => hdisc S (ψ e) η ρ (hψ_bd e) hη hρ_pos h4ρ_le
  choose part val Bad hval_prop hval_const hBad_sub hBad_card hBad_cover using hchoice
  refine ⟨part, val, η, hη, fun e x hx => (hval_prop e x hx).1, hval_const, ?_, ?_⟩
  · intro g hg_bd hg_zero
    rcases hinv g hg_bd hg_zero with hsmall | ⟨e, hcorr⟩
    · exact Or.inl hsmall
    · right
      refine ⟨e, ?_⟩
      have hdiff : |∑ x ∈ S, (f x - g x) * ψ e x - ∑ x ∈ S, (f x - g x) * val e x| ≤ η * (N : ℝ) := by
        rw [← sum_sub_distrib]
        calc |∑ x ∈ S, ((f x - g x) * ψ e x - (f x - g x) * val e x)|
            ≤ ∑ x ∈ S, |(f x - g x) * ψ e x - (f x - g x) * val e x| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ S, η := by
              refine sum_le_sum fun x hx => ?_
              have hfg : |f x - g x| ≤ 1 := by
                have hf01 : 0 ≤ f x ∧ f x ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
                rw [abs_le]
                constructor <;> linarith [(hg_bd x).1, (hg_bd x).2, hf01.1, hf01.2]
              have hv : |ψ e x - val e x| ≤ η := by
                rw [abs_sub_comm]; exact (hval_prop e x hx).2
              rw [← mul_sub, abs_mul]
              calc |f x - g x| * |ψ e x - val e x|
                  ≤ 1 * η := mul_le_mul hfg hv (abs_nonneg _) zero_le_one
                _ = η := one_mul η
          _ = η * (N : ℝ) := by rw [sum_const, nsmul_eq_mul, hS_card, mul_comm]
      have htri := abs_sub_abs_le_abs_sub (∑ x ∈ S, (f x - g x) * ψ e x)
        (∑ x ∈ S, (f x - g x) * val e x)
      linarith
  · intro m es hm
    obtain ⟨P0, hP0_disj, hP0_sub, hP0_bad, hP0_piece⟩ := hosc m es hm
    let P := P0.filter (fun p => ∀ j : Fin m, ∀ x ∈ ap p, ∀ y ∈ ap p, part (es j) x = part (es j) y)
    have hP_sub_P0 : P ⊆ P0 := filter_subset _ _
    refine ⟨P, hP0_disj.subset hP_sub_P0, (biUnion_subset_biUnion_of_subset_left ap hP_sub_P0).trans hP0_sub, ?_, ?_⟩
    · let U := (univ : Finset (Fin m)).biUnion (fun j => Bad (es j))
      have hrem_sub : S \ P.biUnion ap ⊆ (S \ P0.biUnion ap) ∪ U := by
        intro x hx
        obtain ⟨hxS, hxnotP⟩ := mem_sdiff.mp hx
        by_cases hxP0 : x ∈ P0.biUnion ap
        · refine mem_union_right _ ?_
          obtain ⟨p, hp0, hxp⟩ := mem_biUnion.mp hxP0
          have hp_notP : p ∉ P := fun hpP => hxnotP (mem_biUnion.mpr ⟨p, hpP, hxp⟩)
          have hnot_all : ¬(∀ j : Fin m, ∀ y ∈ ap p, ∀ z ∈ ap p, part (es j) y = part (es j) z) := by
            intro hall
            exact hp_notP (mem_filter.mpr ⟨hp0, hall⟩)
          push Not at hnot_all
          obtain ⟨j, y, hyp, z, hzp, hneq⟩ := hnot_all
          have hap_sub : ap p ⊆ S := fun u hu => hP0_sub (mem_biUnion.mpr ⟨p, hp0, hu⟩)
          have hap_osc : ∀ u ∈ ap p, ∀ v ∈ ap p, |ψ (es j) u - ψ (es j) v| < ρ :=
            (hP0_piece p hp0).2.2 j
          have hcov : ap p ⊆ Bad (es j) :=
            hBad_cover (es j) (ap p) hap_sub hap_osc ⟨y, hyp, z, hzp, hneq⟩
          exact mem_biUnion.mpr ⟨j, mem_univ j, hcov hxp⟩
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hxS, hxP0⟩)
      have hU_card : (U.card : ℝ) ≤ (β / 2) * δ ^ (k + 1) * (N : ℝ) := by
        have h1 : (U.card : ℝ) ≤ ∑ j : Fin m, ((Bad (es j)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        have h2 : ∑ j : Fin m, ((Bad (es j)).card : ℝ) ≤ (m : ℝ) * ((4 * ρ / η) * (N : ℝ)) := by
          calc ∑ j : Fin m, ((Bad (es j)).card : ℝ)
              ≤ ∑ _j : Fin m, ((4 * ρ / η) * (N : ℝ)) :=
                sum_le_sum fun j _ => by simpa [hS_card] using hBad_card (es j)
            _ = (m : ℝ) * ((4 * ρ / η) * (N : ℝ)) := by simp [nsmul_eq_mul]
        have h3 : (m : ℝ) * ((4 * ρ / η) * (N : ℝ)) ≤ (β / 2) * δ ^ (k + 1) * (N : ℝ) := by
          calc (m : ℝ) * ((4 * ρ / η) * (N : ℝ))
              ≤ (m : ℝ) * (((β / 2) * δ ^ (k + 1) * η ^ 2) * (N : ℝ)) := by
                gcongr
            _ = ((m : ℝ) * η ^ 2) * ((β / 2) * δ ^ (k + 1) * (N : ℝ)) := by ring
            _ ≤ 1 * ((β / 2) * δ ^ (k + 1) * (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hm (by positivity)
            _ = (β / 2) * δ ^ (k + 1) * (N : ℝ) := one_mul _
        exact h1.trans (h2.trans h3)
      have hcard_union : ((S \ P.biUnion ap).card : ℝ) ≤
          ((S \ P0.biUnion ap).card : ℝ) + (U.card : ℝ) := by
        exact_mod_cast (card_le_card hrem_sub).trans (card_union_le _ _)
      linarith
    · intro p hp
      obtain ⟨hp0, hconst_p⟩ := mem_filter.mp hp
      exact ⟨(hP0_piece p hp0).1, (hP0_piece p hp0).2.1, hconst_p⟩

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1
