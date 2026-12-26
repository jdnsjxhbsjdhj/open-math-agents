import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H2

noncomputable def cosetSum {G : Type} [Group G] (S : Subgroup G)
    (x : MonoidAlgebra ℤ G) (c : G ⧸ S) : ℤ :=
  letI := Classical.decEq (G ⧸ S)
  Finsupp.sum x.coeff fun g r => if (g : G ⧸ S) = c then r else 0

lemma cosetSum_zero {G : Type} [Group G] (S : Subgroup G) (c : G ⧸ S) :
    cosetSum S 0 c = 0 := by
  simp [cosetSum]

lemma cosetSum_add {G : Type} [Group G] (S : Subgroup G)
    (x y : MonoidAlgebra ℤ G) (c : G ⧸ S) :
    cosetSum S (x + y) c = cosetSum S x c + cosetSum S y c := by
  classical
  unfold cosetSum
  rw [MonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' ?_ ?_
  · intro g; split_ifs <;> rfl
  · intro g r₁ r₂; split_ifs <;> simp

lemma cosetSum_neg {G : Type} [Group G] (S : Subgroup G)
    (x : MonoidAlgebra ℤ G) (c : G ⧸ S) :
    cosetSum S (-x) c = -cosetSum S x c := by
  have h := cosetSum_add S x (-x) c
  rw [add_neg_cancel, cosetSum_zero] at h
  omega

lemma cosetSum_sub {G : Type} [Group G] (S : Subgroup G)
    (x y : MonoidAlgebra ℤ G) (c : G ⧸ S) :
    cosetSum S (x - y) c = cosetSum S x c - cosetSum S y c := by
  rw [sub_eq_add_neg, cosetSum_add, cosetSum_neg, sub_eq_add_neg]

lemma cosetSum_zsmul {G : Type} [Group G] (S : Subgroup G)
    (a : ℤ) (x : MonoidAlgebra ℤ G) (c : G ⧸ S) :
    cosetSum S (a • x) c = a * cosetSum S x c := by
  classical
  unfold cosetSum
  change Finsupp.sum (a • x.coeff) _ = _
  rw [Finsupp.sum_smul_index' (by intro g; split_ifs <;> rfl)]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> ring

lemma cosetSum_single {G : Type} [Group G] (S : Subgroup G)
    (g : G) (r : ℤ) (c : G ⧸ S) :
    cosetSum S (MonoidAlgebra.single g r) c =
      letI := Classical.decEq (G ⧸ S)
      if (g : G ⧸ S) = c then r else 0 := by
  unfold cosetSum
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  split_ifs <;> rfl

lemma cosetSum_single_mul {G : Type} [Group G] (S : Subgroup G)
    (g : G) (u : MonoidAlgebra ℤ G) (c : G ⧸ S) :
    cosetSum S (MonoidAlgebra.single g (1 : ℤ) * u) c = cosetSum S u (g⁻¹ • c) := by
  induction u using MonoidAlgebra.induction_on with
  | of k =>
    change cosetSum S (MonoidAlgebra.single g (1 : ℤ) * MonoidAlgebra.single k (1 : ℤ)) c =
      cosetSum S (MonoidAlgebra.single k (1 : ℤ)) (g⁻¹ • c)
    rw [MonoidAlgebra.single_mul_single, one_mul, cosetSum_single, cosetSum_single]
    have hiff : ((g * k : G) : G ⧸ S) = c ↔ (k : G ⧸ S) = g⁻¹ • c := by
      change g • (k : G ⧸ S) = c ↔ (k : G ⧸ S) = g⁻¹ • c
      exact eq_inv_smul_iff.symm
    by_cases h : (k : G ⧸ S) = g⁻¹ • c
    · simp [hiff.mpr h, h]
    · simp [mt hiff.mp h, h]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mul_add, cosetSum_add, cosetSum_add, ih₁, ih₂]
  | smul a f ih =>
    rw [mul_smul_comm, cosetSum_zsmul, cosetSum_zsmul, ih]

lemma cosetSum_mul_eq_zero {G : Type} [Group G] (S : Subgroup G)
    (r u : MonoidAlgebra ℤ G) (hu : ∀ c : G ⧸ S, cosetSum S u c = 0) (c : G ⧸ S) :
    cosetSum S (r * u) c = 0 := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    change cosetSum S (MonoidAlgebra.single g (1 : ℤ) * u) c = 0
    rw [cosetSum_single_mul, hu]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, cosetSum_add, ih₁, ih₂, add_zero]
  | smul a f ih =>
    rw [smul_mul_assoc, cosetSum_zsmul, ih, mul_zero]

lemma cosetSum_eq_zero_of_mem {G : Type} [Group G] (S : Subgroup G)
    {x : MonoidAlgebra ℤ G}
    (hx : x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ S, z = MonoidAlgebra.single h (1 : ℤ) - 1}) :
    ∀ c : G ⧸ S, cosetSum S x c = 0 := by
  classical
  refine Submodule.span_induction (p := fun y _ => ∀ c : G ⧸ S, cosetSum S y c = 0)
    ?_ ?_ ?_ ?_ hx
  · rintro z ⟨h, hh, rfl⟩ c
    have h1 : (1 : MonoidAlgebra ℤ G) = MonoidAlgebra.single (1 : G) (1 : ℤ) := rfl
    rw [h1, cosetSum_sub, cosetSum_single, cosetSum_single]
    have hq : (h : G ⧸ S) = ((1 : G) : G ⧸ S) := by
      rw [QuotientGroup.eq]
      simpa using hh
    by_cases h1c : ((1 : G) : G ⧸ S) = c
    · simp [hq, h1c]
    · simp [hq, h1c]
  · intro c; exact cosetSum_zero S c
  · intro u v _ _ hu hv c
    rw [cosetSum_add, hu c, hv c, add_zero]
  · intro r u _ hu c
    exact cosetSum_mul_eq_zero S r u hu c

lemma mem_of_cosetSum_eq_zero {G : Type} [Group G] (S : Subgroup G)
    {x : MonoidAlgebra ℤ G}
    (hx : ∀ c : G ⧸ S, cosetSum S x c = 0) :
    x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ S, z = MonoidAlgebra.single h (1 : ℤ) - 1} := by
  classical
  let L : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ S, z = MonoidAlgebra.single h (1 : ℤ) - 1}
  let rep : G → G := fun g => Quotient.out (g : G ⧸ S)
  have hrep_sub : ∀ g : G, MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (rep g) (1 : ℤ) ∈ L := by
    intro g
    have hmem : (rep g)⁻¹ * g ∈ S := by
      rw [← QuotientGroup.eq]
      exact Quotient.out_eq (g : G ⧸ S)
    have hgen : MonoidAlgebra.single ((rep g)⁻¹ * g) (1 : ℤ) - 1 ∈ L :=
      Ideal.subset_span ⟨(rep g)⁻¹ * g, hmem, rfl⟩
    have hmul : MonoidAlgebra.single (rep g) (1 : ℤ) *
        (MonoidAlgebra.single ((rep g)⁻¹ * g) (1 : ℤ) - 1) =
        MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (rep g) (1 : ℤ) := by
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel_left]
    rw [← hmul]
    exact L.mul_mem_left _ hgen
  let y : MonoidAlgebra ℤ G :=
    Finset.sum x.coeff.support fun g => x.coeff g • MonoidAlgebra.single (rep g) (1 : ℤ)
  have hx_eq : x = Finset.sum x.coeff.support fun g => x.coeff g • MonoidAlgebra.single g (1 : ℤ) := by
    apply MonoidAlgebra.ext
    ext k
    rw [MonoidAlgebra.coeff_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    change x.coeff k = Finset.sum x.coeff.support fun g => (x.coeff g • Finsupp.single g (1 : ℤ)) k
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hk : k ∈ x.coeff.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro g _ hgk; simp [hgk]
      · intro hk'; exact (hk' hk).elim
    · rw [Finsupp.notMem_support_iff.mp hk]
      symm
      refine Finset.sum_eq_zero fun g hg => ?_
      have hgk : g ≠ k := fun h => hk (h ▸ hg)
      simp [hgk]
  have hdiff : x - y ∈ L := by
    have hsub : x - y =
        Finset.sum x.coeff.support fun g =>
          x.coeff g • (MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single (rep g) (1 : ℤ)) := by
      conv_lhs => rw [hx_eq]
      simp only [y, Finset.sum_sub_distrib, smul_sub]
    rw [hsub]
    refine L.sum_mem fun g _ => ?_
    exact ((L.restrictScalars ℤ).smul_mem (x.coeff g) (hrep_sub g))
  have hy_zero : y = 0 := by
    apply MonoidAlgebra.ext
    ext k
    rw [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
    change (Finset.sum x.coeff.support fun g => (x.coeff g • Finsupp.single (rep g) (1 : ℤ)) k) = 0
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hk : rep k = k
    · have hsum : (Finset.sum x.coeff.support fun g => x.coeff g * (Finsupp.single (rep g) (1 : ℤ) k)) =
          cosetSum S x (k : G ⧸ S) := by
        unfold cosetSum
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finsupp.single_apply]
        have hiff : rep g = k ↔ (g : G ⧸ S) = (k : G ⧸ S) := by
          constructor
          · intro h
            have h1 : (rep g : G ⧸ S) = (g : G ⧸ S) := Quotient.out_eq (g : G ⧸ S)
            rw [← h1, h]
          · intro h
            change Quotient.out (g : G ⧸ S) = k
            rw [h]
            exact hk
        by_cases hcond : (g : G ⧸ S) = (k : G ⧸ S)
        · rw [if_pos (hiff.mpr hcond), if_pos hcond, mul_one]
        · rw [if_neg (mt hiff.mp hcond), if_neg hcond, mul_zero]
      rw [hsum, hx (k : G ⧸ S)]
    · refine Finset.sum_eq_zero fun g _ => ?_
      rw [Finsupp.single_apply]
      have hne : rep g ≠ k := by
        intro h
        have h1 : (rep g : G ⧸ S) = (g : G ⧸ S) := Quotient.out_eq (g : G ⧸ S)
        have h2 : (k : G ⧸ S) = (g : G ⧸ S) := by rw [← h, h1]
        apply hk
        change Quotient.out (k : G ⧸ S) = k
        rw [h2]
        exact h
      rw [if_neg hne, mul_zero]
  rw [hy_zero, sub_zero] at hdiff
  exact hdiff

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1.H2 := by
  intro G _ S m hm x hx
  apply OMA.P_mo_474516_R1_H3_R1_H3_R1_H2.mem_of_cosetSum_eq_zero S
  intro c
  have h0 := OMA.P_mo_474516_R1_H3_R1_H3_R1_H2.cosetSum_eq_zero_of_mem S hx c
  rw [OMA.P_mo_474516_R1_H3_R1_H3_R1_H2.cosetSum_zsmul] at h0
  have hm' : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  exact (mul_eq_zero.mp h0).resolve_left hm'
