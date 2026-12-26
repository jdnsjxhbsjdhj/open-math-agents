-- Credit: @longvvy
import OMAReductions.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H2_R1
import Mathlib

namespace Erdos654Aux
open EuclideanGeometry Filter Finset
open scoped Classical

lemma bisector_card (A : Finset ℝ²) (hA : NonTrilinear (A : Set ℝ²)) (y z : ℝ²) (hyz : y ≠ z) :
    #(A.filter fun x => dist y x = dist z x) ≤ 2 := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_ge hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hlt
  have hmem : ∀ x ∈ A.filter (fun x => dist y x = dist z x),
      x ∈ (AffineSubspace.perpBisector y z : Set ℝ²) := by
    intro x hx
    rw [mem_filter] at hx
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    rw [dist_comm x y, dist_comm x z]
    exact hx.2
  have : Fact (Module.finrank ℝ ℝ² = 1 + 1) := ⟨by simp⟩
  have hcol : Collinear ℝ (AffineSubspace.perpBisector y z : Set ℝ²) := by
    rw [collinear_iff_finrank_le_one]
    show Module.finrank ℝ (AffineSubspace.perpBisector y z).direction ≤ 1
    rw [AffineSubspace.direction_perpBisector]
    exact (Submodule.finrank_orthogonal_span_singleton (n := 1) (v := z -ᵥ y)
      (vsub_ne_zero.2 hyz.symm)).le
  have hnc := hA (by exact_mod_cast (mem_filter.1 ha).1) (by exact_mod_cast (mem_filter.1 hb).1)
    (by exact_mod_cast (mem_filter.1 hc).1) hab hbc hac
  apply hnc
  refine hcol.subset ?_
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact hmem _ ha
  · exact hmem _ hb
  · exact hmem _ hc

def EE (A : Finset ℝ²) (y z : ℝ²) : Prop := y ≠ z ∧ ∃ x ∈ A, dist y x = dist z x

noncomputable def deg (A : Finset ℝ²) (z : ℝ²) : ℕ := #(A.filter fun y => EE A y z)

noncomputable def Ep (A : Finset ℝ²) : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter fun p => EE A p.1 p.2

noncomputable def sh (A : Finset ℝ²) (x : ℝ²) : Finset ℝ :=
  ((A.erase x).image fun y ↦ dist y x).filter
    fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2

noncomputable def TT (A : Finset ℝ²) (x : ℝ²) : Finset (ℝ² × ℝ²) :=
  ((A.erase x) ×ˢ (A.erase x)).filter fun p =>
    p.1 ≠ p.2 ∧ dist p.1 x = dist p.2 x ∧
      #((A.erase x).filter fun w => dist w x = dist p.1 x) = 2

lemma two_mul_card_sh_le (A : Finset ℝ²) (x : ℝ²) : 2 * #(sh A x) ≤ #(TT A x) := by
  have hmaps : ∀ p ∈ TT A x, dist p.1 x ∈ sh A x := by
    intro p hp
    simp only [TT, mem_filter, mem_product] at hp
    simp only [sh, mem_filter, mem_image]
    exact ⟨⟨p.1, hp.1.1, rfl⟩, hp.2.2.2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have key : ∀ r ∈ sh A x, 2 ≤ #((TT A x).filter fun p => dist p.1 x = r) := by
    intro r hr
    simp only [sh, mem_filter] at hr
    obtain ⟨u, v, huv, hF⟩ := card_eq_two.1 hr.2
    have hu : u ∈ (A.erase x).filter fun y => dist y x = r := by rw [hF]; simp
    have hv : v ∈ (A.erase x).filter fun y => dist y x = r := by rw [hF]; simp
    rw [mem_filter] at hu hv
    have hsub : ({(u, v), (v, u)} : Finset (ℝ² × ℝ²)) ⊆
        (TT A x).filter fun p => dist p.1 x = r := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp only [TT, mem_filter, mem_product]
        exact ⟨⟨⟨hu.1, hv.1⟩, huv, by rw [hu.2, hv.2], by rw [hu.2]; exact hr.2⟩, hu.2⟩
      · simp only [TT, mem_filter, mem_product]
        exact ⟨⟨⟨hv.1, hu.1⟩, huv.symm, by rw [hu.2, hv.2], by rw [hv.2]; exact hr.2⟩, hv.2⟩
    have hne : ((u, v) : ℝ² × ℝ²) ≠ (v, u) := fun h => huv (by simpa using congrArg Prod.fst h)
    calc 2 = #({(u, v), (v, u)} : Finset (ℝ² × ℝ²)) := (card_pair hne).symm
      _ ≤ _ := card_le_card hsub
  calc 2 * #(sh A x) = ∑ _r ∈ sh A x, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum key

lemma sum_TT_le (A : Finset ℝ²) (hA : NonTrilinear (A : Set ℝ²)) :
    ∑ x ∈ A, #(TT A x) ≤ 2 * #(Ep A) := by
  have hsub : ∀ x ∈ A, TT A x ⊆ Ep A := by
    intro x hx p hp
    simp only [TT, Ep, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨mem_of_mem_erase hp.1.1, mem_of_mem_erase hp.1.2⟩, hp.2.1, x, hx, hp.2.2.1⟩
  calc ∑ x ∈ A, #(TT A x) = ∑ x ∈ A, ∑ p ∈ Ep A, if p ∈ TT A x then 1 else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hsub x hx)]
    _ = ∑ p ∈ Ep A, ∑ x ∈ A, if p ∈ TT A x then 1 else 0 := sum_comm
    _ ≤ ∑ _p ∈ Ep A, 2 := by
        refine sum_le_sum fun p hp => ?_
        rw [← card_filter]
        have hp' := (mem_filter.1 hp).2
        refine (card_le_card ?_).trans (bisector_card A hA p.1 p.2 hp'.1)
        intro x hx
        simp only [mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        have := hx.2
        simp only [TT, mem_filter, mem_product] at this
        exact this.2.2.1
    _ = 2 * #(Ep A) := by rw [sum_const, smul_eq_mul, mul_comm]

lemma card_Ep (A : Finset ℝ²) : #(Ep A) = ∑ z ∈ A, deg A z := by
  unfold Ep deg
  rw [card_filter, sum_product_right]
  refine sum_congr rfl fun z _ => ?_
  rw [card_filter]

lemma sum_C (A : Finset ℝ²) :
    ∑ p ∈ A ×ˢ A, #(A.filter fun z => EE A p.1 z ∧ EE A p.2 z) = ∑ z ∈ A, (deg A z) ^ 2 := by
  have h1 : ∀ z, (deg A z) ^ 2 =
      ∑ y ∈ A, ∑ y' ∈ A, (if EE A y z ∧ EE A y' z then 1 else 0) := by
    intro z
    rw [sq]
    unfold deg
    rw [card_filter, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    split_ifs <;> simp_all
  calc ∑ p ∈ A ×ˢ A, #(A.filter fun z => EE A p.1 z ∧ EE A p.2 z)
      = ∑ y ∈ A, ∑ y' ∈ A, ∑ z ∈ A, (if EE A y z ∧ EE A y' z then 1 else 0) := by
        rw [sum_product]
        simp only [card_filter]
    _ = ∑ y ∈ A, ∑ z ∈ A, ∑ y' ∈ A, (if EE A y z ∧ EE A y' z then 1 else 0) :=
        sum_congr rfl fun y _ => sum_comm
    _ = ∑ z ∈ A, ∑ y ∈ A, ∑ y' ∈ A, (if EE A y z ∧ EE A y' z then 1 else 0) := sum_comm
    _ = ∑ z ∈ A, (deg A z) ^ 2 := sum_congr rfl fun z _ => (h1 z).symm

theorem erdos_H1 : OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H2_R1.H1
  intro A hA E C
  have h1 := sum_TT_le A hA.1
  have h2 : 2 * ∑ x ∈ A, #(sh A x) ≤ ∑ x ∈ A, #(TT A x) := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => two_mul_card_sh_le A x
  have hS : ∑ x ∈ A, #(sh A x) ≤ ∑ z ∈ A, deg A z := by
    rw [← card_Ep]
    omega
  have hC : ∑ p ∈ A ×ˢ A, C p = ∑ z ∈ A, (deg A z) ^ 2 := by
    have hh := sum_C A
    unfold EE at hh
    simp only [C, E]
    convert hh
  have cs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun z => (deg A z : ℝ))
  have hSR : ((∑ x ∈ A, #(sh A x) : ℕ) : ℝ) ≤ ∑ z ∈ A, (deg A z : ℝ) := by
    exact_mod_cast hS
  have hCR : ∑ p ∈ A ×ˢ A, (C p : ℝ) = ∑ z ∈ A, (deg A z : ℝ) ^ 2 := by
    exact_mod_cast hC
  calc ((∑ x ∈ A, #(sh A x) : ℕ) : ℝ) ^ 2 ≤ (∑ z ∈ A, (deg A z : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hSR 2
    _ ≤ (#A : ℝ) * ∑ z ∈ A, (deg A z : ℝ) ^ 2 := cs
    _ = (#A : ℝ) * ∑ p ∈ A ×ˢ A, (C p : ℝ) := by rw [hCR]

end Erdos654Aux

theorem OMA.solution :
    OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H2_R1.H1 :=
  Erdos654Aux.erdos_H1
