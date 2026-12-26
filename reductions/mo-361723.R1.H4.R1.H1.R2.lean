import OMAReductions.R_mo_361723_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction R2 for mo-361723.R1.H4.R1.H1 (cell trading to a 2-stage attaching complex with
invertible degree matrix).

This reduction proves the complete topological, combinatorial-realization, and algebraic bridge
directly in Lean:
1. Geometric realization equivalence between cliqueRealization G, simpReal F, activeReal F, and
   the barycentric order-complex realization orderReal F (explicit inverse homeomorphism).
2. Simple-homotopy invariance of ContractibleSpace on orderReal: face-poset isomorphisms induce
   explicit homeomorphisms, and elementary simplicial collapses induce explicit strong deformation
   retractions on activeReal, hence ContractibleSpace propagates from cliqueRealization G to the
   2-stage simplicial attaching model K(n, r1, r2, m, S, f).
3. Continuous pinch maps hpf i j : |S j| -> B = dDelta^{n+1} and extraction of the integral degree
   matrix A : Matrix (Fin r1) (Fin r2) Z from H_n(B; Z) ≅ Z via compact-to-T2 inversion of hPsi j.
4. Algebraic deduction of r1 = r2 and IsUnit A.det from bijectivity of Matrix.mulVec A.

The remaining three hypotheses isolate the three standard orthogonal theorems:
- H1: Simplicial cell trading from a contractible finite simplicial complex F to a 2-stage
      (n, n+1)-attaching model K(n, r1, r2, m, S, f) with n >= 2.
- H2: Integral homology of the n-sphere boundary B = dDelta^{n+1} is Z for n >= 2.
- H3: Cellular boundary bijectivity for a contractible 2-stage attaching model K(n, r1, r2, m, S, f).
-/

open CategoryTheory AlgebraicTopology OMA.S_mo_361723 Finset Sum Matrix Function

namespace OMA.R_mo_361723_R1_H4_R1_H1_R2

open Classical

/-! ### Part 1: Simplicial realizations and barycentric subdivision homeomorphism -/

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private def simpReal {Z : Type} [Fintype Z] (C : Finset (Finset Z)) : Set (Z → ℝ) :=
  {x | x ∈ stdSimplex ℝ Z ∧ ∃ σ ∈ C, ∀ u, 0 < x u → u ∈ σ}

private noncomputable def verts {Z : Type} (C : Finset (Finset Z)) : Finset Z :=
  C.biUnion id

private def activeReal {Z : Type} (C : Finset (Finset Z)) : Set (↥(verts C) → ℝ) :=
  {x | x ∈ stdSimplex ℝ ↥(verts C) ∧ ∃ σ ∈ C, ∀ u : ↥(verts C), 0 < x u → u.1 ∈ σ}

private def orderReal {Z : Type} (C : Finset (Finset Z)) : Set (↥C → ℝ) :=
  {x | x ∈ stdSimplex ℝ ↥C ∧ ∀ a b : ↥C, 0 < x a → 0 < x b → a.1 ⊆ b.1 ∨ b.1 ⊆ a.1}

private lemma mem_verts_of_mem {Z : Type} {C : Finset (Finset Z)} {σ : Finset Z} {v : Z}
    (hσ : σ ∈ C) (hv : v ∈ σ) : v ∈ verts C :=
  Finset.mem_biUnion.mpr ⟨σ, hσ, hv⟩

private lemma cliqueRealization_eq_simpReal {X : Type} [Fintype X] (G : SimpleGraph X)
    (F : Finset (Finset X)) (hF : ∀ s, s ∈ F ↔ s.Nonempty ∧ G.IsClique (s : Set X)) :
    cliqueRealization G = simpReal F := by
  ext x
  simp only [cliqueRealization, simpReal, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hx
  constructor
  · intro hcl
    let σ : Finset X := univ.filter fun u => 0 < x u
    have hσne : σ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hzero : ∀ u : X, x u = 0 := by
        intro u
        have hle := hx.1 u
        by_contra hne
        have hpos : 0 < x u := lt_of_le_of_ne hle (Ne.symm hne)
        have hmem : u ∈ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
        rw [h] at hmem
        simp at hmem
      have hsum : ∑ u : X, x u = 0 := Finset.sum_eq_zero fun u _ => hzero u
      linarith [hx.2]
    refine ⟨σ, (hF σ).mpr ⟨hσne, ?_⟩, fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    intro v hv w hw hvw
    exact hcl v w hvw (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2
  · rintro ⟨σ, hσ, hsupp⟩ v w hvw hv hw
    exact ((hF σ).mp hσ).2 (hsupp v hv) (hsupp w hw) hvw

private noncomputable def simpReal_homeo_activeReal {Z : Type} [Fintype Z]
    (C : Finset (Finset Z)) : ↥(simpReal C) ≃ₜ ↥(activeReal C) where
  toFun x := ⟨fun u => x.1 u.1, by
    refine ⟨⟨fun u => x.2.1.1 u.1, ?_⟩, ?_⟩
    · have hzero : ∀ u : Z, u ∉ verts C → x.1 u = 0 := by
        intro u hu
        obtain ⟨σ, hσ, hsupp⟩ := x.2.2
        by_contra hne
        have hpos : 0 < x.1 u := lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne)
        exact hu (mem_verts_of_mem hσ (hsupp u hpos))
      calc ∑ u : ↥(verts C), x.1 u.1
          = ∑ u ∈ verts C, x.1 u := by
            rw [← Finset.sum_coe_sort (verts C) x.1]
        _ = ∑ u : Z, x.1 u :=
            Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hzero u hu
        _ = 1 := x.2.1.2
    · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
      exact ⟨σ, hσ, fun u hu => hsupp u.1 hu⟩⟩
  invFun y := ⟨fun u => if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0, by
    refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
    · dsimp only
      split_ifs with h
      · exact y.2.1.1 ⟨u, h⟩
      · exact le_rfl
    · calc ∑ u : Z, (if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0)
          = ∑ u ∈ verts C, (if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0) :=
            (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [hu]).symm
        _ = ∑ u : ↥(verts C), y.1 u := by
            rw [← Finset.sum_coe_sort (verts C) (fun u => if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [u.2]
        _ = 1 := y.2.1.2
    · obtain ⟨σ, hσ, hsupp⟩ := y.2.2
      refine ⟨σ, hσ, fun u hu => ?_⟩
      by_cases h : u ∈ verts C
      · simp only [dif_pos h] at hu
        exact hsupp ⟨u, h⟩ hu
      · simp only [dif_neg h] at hu
        exact absurd hu (lt_irrefl 0)⟩
  left_inv x := by
    apply Subtype.ext
    funext u
    dsimp only
    split_ifs with h
    · rfl
    · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
      symm
      by_contra hne
      have hpos : 0 < x.1 u := lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne)
      exact h (mem_verts_of_mem hσ (hsupp u hpos))
  right_inv y := by
    apply Subtype.ext
    funext u
    simp [u.2]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    exact (continuous_apply u.1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    by_cases h : u ∈ verts C
    · simp only [dif_pos h]
      exact (continuous_apply (⟨u, h⟩ : ↥(verts C))).comp continuous_subtype_val
    · simp only [dif_neg h]
      exact continuous_const

private noncomputable def orderReal_homeo_of_facePosetIso {Z Y : Type}
    {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D)
    (he : ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) :
    ↥(orderReal C) ≃ₜ ↥(orderReal D) where
  toFun x := ⟨fun b => x.1 (e.symm b), by
    refine ⟨⟨fun b => x.2.1.1 (e.symm b), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp e.symm x.1]; exact x.2.1.2
    · intro a b ha hb
      rcases x.2.2 (e.symm a) (e.symm b) ha hb with h | h
      · left; simpa using (he (e.symm a) (e.symm b)).mp h
      · right; simpa using (he (e.symm b) (e.symm a)).mp h⟩
  invFun y := ⟨fun a => y.1 (e a), by
    refine ⟨⟨fun a => y.2.1.1 (e a), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp e y.1]; exact y.2.1.2
    · intro a b ha hb
      rcases y.2.2 (e a) (e b) ha hb with h | h
      · left; exact (he a b).mpr h
      · right; exact (he b a).mpr h⟩
  left_inv x := by apply Subtype.ext; funext a; simp
  right_inv y := by apply Subtype.ext; funext b; simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
    exact (continuous_apply (e.symm b)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact (continuous_apply (e a)).comp continuous_subtype_val

private lemma compactSpace_orderReal {Z : Type} (C : Finset (Finset Z)) :
    CompactSpace ↥(orderReal C) := by
  have heq : orderReal C =
      stdSimplex ℝ ↥C ∩
        ⋂ (a : ↥C) (b : ↥C) (_ : ¬ (a.1 ⊆ b.1 ∨ b.1 ⊆ a.1)),
          ({x : ↥C → ℝ | x a = 0} ∪ {x : ↥C → ℝ | x b = 0}) := by
    ext x
    simp only [orderReal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨hx, hch⟩
      refine ⟨hx, fun a b hnc => ?_⟩
      by_cases ha : x a = 0
      · exact Or.inl ha
      · right
        by_contra hb
        have hpa : 0 < x a := lt_of_le_of_ne (hx.1 a) (Ne.symm ha)
        have hpb : 0 < x b := lt_of_le_of_ne (hx.1 b) (Ne.symm hb)
        exact hnc (hch a b hpa hpb)
    · rintro ⟨hx, hcl⟩
      refine ⟨hx, fun a b ha hb => ?_⟩
      by_contra hnc
      rcases hcl a b hnc with h | h
      · exact (ne_of_gt ha) h
      · exact (ne_of_gt hb) h
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ ↥C) ?_
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact (isClosed_eq (continuous_apply a) continuous_const).union
    (isClosed_eq (continuous_apply b) continuous_const)

private lemma compactSpace_simpReal {Z : Type} [Fintype Z] (C : Finset (Finset Z)) :
    CompactSpace ↥(simpReal C) := by
  have heq : simpReal C =
      stdSimplex ℝ Z ∩ ⋃ σ ∈ C, ⋂ (u : Z) (_ : u ∉ σ), {x : Z → ℝ | x u = 0} := by
    ext x
    simp only [simpReal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx, σ, hσ, hsupp⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hne
      exact hu (hsupp u (lt_of_le_of_ne (hx.1 u) (Ne.symm hne)))
    · rintro ⟨hx, σ, hσ, hzero⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hnot
      exact (ne_of_gt hu) (hzero u hnot)
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ Z) ?_
  refine C.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply u) continuous_const

private noncomputable def baryFun {Z : Type} (C : Finset (Finset Z)) (y : ↥C → ℝ)
    (v : ↥(verts C)) : ℝ :=
  ∑ a : ↥C with v.1 ∈ a.1, y a / (a.1.card : ℝ)

private lemma sum_baryFun {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥C → ℝ) : ∑ v : ↥(verts C), baryFun C y v = ∑ a : ↥C, y a := by
  simp only [baryFun]
  have h1 : ∀ v : ↥(verts C),
      (∑ a : ↥C with v.1 ∈ a.1, y a / (a.1.card : ℝ)) =
      ∑ a : ↥C, if v.1 ∈ a.1 then y a / (a.1.card : ℝ) else 0 := by
    intro v; rw [Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1).card = a.1.card := by
    refine Finset.card_bij (fun (v : ↥(verts C)) _ => v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v1 _ v2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  rw [hcard]
  have hne : (a.1.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hC a.1 a.2).1)
  exact mul_div_cancel₀ (y a) hne

private lemma baryFun_mem_activeReal {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥(orderReal C)) : baryFun C y.1 ∈ activeReal C := by
  refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
  · refine Finset.sum_nonneg fun a _ => div_nonneg (y.2.1.1 a) (Nat.cast_nonneg _)
  · rw [sum_baryFun hC y.1, y.2.1.2]
  · let suppY : Finset ↥C := Finset.univ.filter fun a => 0 < y.1 a
    have hne : suppY.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hzero : ∀ a : ↥C, y.1 a = 0 := by
        intro a
        by_contra hne'
        have hpos : 0 < y.1 a := lt_of_le_of_ne (y.2.1.1 a) (Ne.symm hne')
        have hmem : a ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        rw [h] at hmem; simp at hmem
      have hsum : ∑ a : ↥C, y.1 a = 0 := Finset.sum_eq_zero fun a _ => hzero a
      linarith [y.2.1.2]
    obtain ⟨σ, hσsupp, hσmax⟩ := Finset.exists_max_image suppY (fun a => a.1.card) hne
    have hsub_all : ∀ a ∈ suppY, a.1 ⊆ σ.1 := by
      intro a ha
      rcases y.2.2 a σ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hσsupp).2 with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hσmax a ha)).symm.subset
    refine ⟨σ.1, σ.2, fun v hv => ?_⟩
    by_contra hvnot
    have hzero : baryFun C y.1 v = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hva : v.1 ∈ a.1 := (Finset.mem_filter.mp ha).2
      have hya : y.1 a = 0 := by
        by_contra hne'
        have hpos : 0 < y.1 a := lt_of_le_of_ne (y.2.1.1 a) (Ne.symm hne')
        have ha_mem : a ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        exact hvnot (hsub_all a ha_mem hva)
      simp [hya]
    linarith

private noncomputable def minIn {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1).inf'
    (by
      obtain ⟨w, hw⟩ := (hC a.1 a.2).1
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    x

private noncomputable def maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (insert (0 : ℝ) ((Finset.univ.filter fun v : ↥(verts C) => v.1 ∉ a.1).image x)).max'
    (Finset.insert_nonempty _ _)

private noncomputable def baryInvFun {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (a.1.card : ℝ) * max 0 (minIn hC x a - maxOut C x a)

private lemma minIn_le {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) {v : ↥(verts C)} (hv : v.1 ∈ a.1) :
    minIn hC x a ≤ x v :=
  Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

private lemma le_minIn {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) {r : ℝ} (h : ∀ v : ↥(verts C), v.1 ∈ a.1 → r ≤ x v) :
    r ≤ minIn hC x a :=
  Finset.le_inf' _ _ fun v hv => h v (Finset.mem_filter.mp hv).2

private lemma exists_minIn_eq {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) :
    ∃ v : ↥(verts C), v.1 ∈ a.1 ∧ x v = minIn hC x a := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1)
    (by
      obtain ⟨w, hw⟩ := (hC a.1 a.2).1
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    x
  exact ⟨v, (Finset.mem_filter.mp hv).2, heq.symm⟩

private lemma zero_le_maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) : 0 ≤ maxOut C x a :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

private lemma le_maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) {v : ↥(verts C)} (hv : v.1 ∉ a.1) :
    x v ≤ maxOut C x a :=
  Finset.le_max' _ (x v) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩))

private lemma maxOut_le {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) {r : ℝ} (hr0 : 0 ≤ r)
    (h : ∀ v : ↥(verts C), v.1 ∉ a.1 → x v ≤ r) : maxOut C x a ≤ r := by
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact hr0
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy'
    exact h v (Finset.mem_filter.mp hv).2

private lemma sum_pred_telescope :
    ∀ n : ℕ, ∀ S : Finset ℝ, S.card = n → (∀ t ∈ S, 0 < t) →
      ∑ t ∈ S, (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) =
      (insert (0 : ℝ) S).max' (Finset.insert_nonempty _ _) := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp
  | succ n ih =>
    intro S hcard hpos
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M : ℝ := S.max' hSne
    have hM_mem : M ∈ S := Finset.max'_mem S hSne
    let S' : Finset ℝ := S.erase M
    have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hM_mem, hcard]; simp
    have hS'pos : ∀ t ∈ S', 0 < t := fun t ht => hpos t (Finset.mem_of_mem_erase ht)
    have hih := ih S' hS'card hS'pos
    have hfilt_M : S.filter (· < M) = S' := by
      ext t
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨htS, htlt⟩; exact ⟨ne_of_lt htlt, htS⟩
      · rintro ⟨htne, htS⟩
        exact ⟨htS, lt_of_le_of_ne (Finset.le_max' S t htS) htne⟩
    have hfilt_lt : ∀ t ∈ S', S.filter (· < t) = S'.filter (· < t) := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have htlt : t < M := lt_of_le_of_ne (Finset.le_max' S t ht'.2) ht'.1
      ext u
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨huS, hult⟩
        exact ⟨⟨ne_of_lt (hult.trans htlt), huS⟩, hult⟩
      · rintro ⟨⟨_, huS⟩, hult⟩
        exact ⟨huS, hult⟩
    have hmax_ins : (insert (0 : ℝ) S).max' (Finset.insert_nonempty _ _) = M := by
      refine le_antisymm ?_ (Finset.le_max' _ M (Finset.mem_insert_of_mem hM_mem))
      refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact le_of_lt (hpos M hM_mem)
      · exact Finset.le_max' S y hyS
    rw [← Finset.add_sum_erase S _ hM_mem, hfilt_M]
    have hsum_eq :
        ∑ t ∈ S', (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) =
        ∑ t ∈ S', (t - (insert (0 : ℝ) (S'.filter (· < t))).max' (Finset.insert_nonempty _ _)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hfilt_lt t ht]
    change (M - (insert (0 : ℝ) S').max' (Finset.insert_nonempty _ _)) +
      ∑ t ∈ S', (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) = _
    rw [hsum_eq, hih, hmax_ins]
    ring

private lemma baryInv_bary {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥(orderReal C)) : baryInvFun hC (baryFun C y.1) = y.1 := by
  funext a
  simp only [baryInvFun]
  have hcard_pos : (0 : ℝ) < (a.1.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hC a.1 a.2).1)
  have hcard_ne : (a.1.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  by_cases hya : 0 < y.1 a
  · let S_ge : Finset ↥C := Finset.univ.filter fun b => a.1 ⊆ b.1
    let S_gt : Finset ↥C := Finset.univ.filter fun b => a.1 ⊂ b.1
    have hval_in : ∀ v : ↥(verts C), v.1 ∈ a.1 →
        (∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ)) ≤ baryFun C y.1 v := by
      intro v hv
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2 hv⟩
    have hmin_ge : (∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ)) ≤ minIn hC (baryFun C y.1) a :=
      le_minIn hC _ a hval_in
    have hmin_le : minIn hC (baryFun C y.1) a ≤ ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) := by
      let subSupp : Finset ↥C := Finset.univ.filter fun b => b.1 ⊂ a.1 ∧ 0 < y.1 b
      have hex_v0 : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ ∀ b ∈ subSupp, v0.1 ∉ b.1 := by
        by_cases hsub : subSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image subSupp (fun b => b.1.card) hsub
          have hss : bmax.1 ⊂ a.1 := (Finset.mem_filter.mp hbmax).2.1
          obtain ⟨w, hwa, hwb⟩ := Finset.exists_of_ssubset hss
          refine ⟨⟨w, mem_verts_of_mem a.2 hwa⟩, hwa, fun b hb hwb' => hwb ?_⟩
          rcases y.2.2 b bmax (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hbmax).2.2 with h1 | h2
          · exact h1 hwb'
          · exact (Finset.eq_of_subset_of_card_le h2 (hbmax_card b hb)).symm.subset hwb'
        · rw [Finset.not_nonempty_iff_eq_empty] at hsub
          obtain ⟨w, hwa⟩ := (hC a.1 a.2).1
          exact ⟨⟨w, mem_verts_of_mem a.2 hwa⟩, hwa, fun b hb => by rw [hsub] at hb; simp at hb⟩
      obtain ⟨v0, hv0a, hv0not⟩ := hex_v0
      have hbv0 : baryFun C y.1 v0 = ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) := by
        simp only [baryFun]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2 hv0a⟩
        · intro b hb hnotge_mem
          have hv0b : v0.1 ∈ b.1 := (Finset.mem_filter.mp hb).2
          have hnotge : ¬ (a.1 ⊆ b.1) := fun h =>
            hnotge_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
          have hyb : y.1 b = 0 := by
            by_contra hne'
            have hpb : 0 < y.1 b := lt_of_le_of_ne (y.2.1.1 b) (Ne.symm hne')
            rcases y.2.2 a b hya hpb with h1 | h2
            · exact hnotge h1
            · have hss : b.1 ⊂ a.1 := Finset.ssubset_iff_subset_ne.mpr
                ⟨h2, fun heq => hnotge (heq ▸ subset_rfl)⟩
              exact hv0not b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hss, hpb⟩) hv0b
          simp [hyb]
      rw [← hbv0]
      exact minIn_le hC _ a hv0a
    have hmin_eq : minIn hC (baryFun C y.1) a = ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) :=
      le_antisymm hmin_le hmin_ge
    have hmax_le : maxOut C (baryFun C y.1) a ≤ ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) := by
      refine maxOut_le C _ a (Finset.sum_nonneg fun b _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _)) ?_
      intro v hvnot
      simp only [baryFun]
      have hsub : (Finset.univ.filter fun b : ↥C => v.1 ∈ b.1 ∧ 0 < y.1 b) ⊆ S_gt := by
        intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
        rcases y.2.2 a b hya hb'.2 with h1 | h2
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun heq => hvnot (heq ▸ hb'.1)⟩
        · exact absurd (h2 hb'.1) hvnot
      calc ∑ b : ↥C with v.1 ∈ b.1, y.1 b / (b.1.card : ℝ)
          = ∑ b : ↥C with v.1 ∈ b.1 ∧ 0 < y.1 b, y.1 b / (b.1.card : ℝ) := by
            symm
            refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
            intro b hb hnot
            have hnotpos : ¬ (0 < y.1 b) := fun hp =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
            have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
            simp [hy0]
        _ ≤ ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
    have hmax_ge : (∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ)) ≤ maxOut C (baryFun C y.1) a := by
      let supSupp : Finset ↥C := Finset.univ.filter fun b => a.1 ⊂ b.1 ∧ 0 < y.1 b
      by_cases hsup : supSupp.Nonempty
      · obtain ⟨bmin, hbmin, hbmin_card⟩ := Finset.exists_min_image supSupp (fun b => b.1.card) hsup
        have hss : a.1 ⊂ bmin.1 := (Finset.mem_filter.mp hbmin).2.1
        obtain ⟨w, hwb, hwa⟩ := Finset.exists_of_ssubset hss
        let v1 : ↥(verts C) := ⟨w, mem_verts_of_mem bmin.2 hwb⟩
        have hle_v1 : ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) ≤ baryFun C y.1 v1 := by
          have hsub : supSupp ⊆ Finset.univ.filter fun b : ↥C => v1.1 ∈ b.1 := by
            intro b hb
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
            rcases y.2.2 bmin b (Finset.mem_filter.mp hbmin).2.2 (Finset.mem_filter.mp hb).2.2 with h1 | h2
            · exact h1 hwb
            · exact (Finset.eq_of_subset_of_card_le h2 (hbmin_card b hb)).symm.subset hwb
          calc ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ)
              = ∑ b ∈ supSupp, y.1 b / (b.1.card : ℝ) := by
                symm
                refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
                intro b hb hnot
                have hnotpos : ¬ (0 < y.1 b) := fun hp =>
                  hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
                have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
                simp [hy0]
            _ ≤ baryFun C y.1 v1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
        exact hle_v1.trans (le_maxOut C _ a hwa)
      · rw [Finset.not_nonempty_iff_eq_empty] at hsup
        have hsum0 : ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hnotpos : ¬ (0 < y.1 b) := fun hp => by
            have hm : b ∈ supSupp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩
            rw [hsup] at hm; simp at hm
          have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
          simp [hy0]
        rw [hsum0]
        exact zero_le_maxOut C _ a
    have hmax_eq : maxOut C (baryFun C y.1) a = ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) :=
      le_antisymm hmax_le hmax_ge
    have hS_eq : S_ge = insert a S_gt := by
      ext b
      simp only [S_ge, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases eq_or_ssubset_of_subset h with heq | hss
        · exact Or.inl (Subtype.ext heq.symm)
        · exact Or.inr hss
      · rintro (rfl | hss)
        · exact subset_rfl
        · exact hss.subset
    have ha_not : a ∉ S_gt := by simp [S_gt]
    rw [hmin_eq, hmax_eq, hS_eq, Finset.sum_insert ha_not]
    have hdiff : y.1 a / (a.1.card : ℝ) + ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) -
        ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) = y.1 a / (a.1.card : ℝ) := by ring
    rw [hdiff, max_eq_right (div_nonneg (le_of_lt hya) (le_of_lt hcard_pos)),
      mul_div_cancel₀ _ hcard_ne]
  · have hya0 : y.1 a = 0 := le_antisymm (le_of_not_gt hya) (y.2.1.1 a)
    rw [hya0]
    suffices hle : minIn hC (baryFun C y.1) a ≤ maxOut C (baryFun C y.1) a by
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    let supSupp : Finset ↥C := Finset.univ.filter fun b => a.1 ⊆ b.1 ∧ 0 < y.1 b
    by_cases hsup : supSupp.Nonempty
    · obtain ⟨bmin, hbmin, hbmin_card⟩ := Finset.exists_min_image supSupp (fun b => b.1.card) hsup
      have hsub_ab : a.1 ⊆ bmin.1 := (Finset.mem_filter.mp hbmin).2.1
      have hne_ab : a.1 ≠ bmin.1 := by
        intro heq
        have : a = bmin := Subtype.ext heq
        subst this
        exact absurd (Finset.mem_filter.mp hbmin).2.2 (by linarith)
      have hss_ab : a.1 ⊂ bmin.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ab, hne_ab⟩
      obtain ⟨w1, hw1b, hw1a⟩ := Finset.exists_of_ssubset hss_ab
      let v1 : ↥(verts C) := ⟨w1, mem_verts_of_mem bmin.2 hw1b⟩
      let subSupp : Finset ↥C := Finset.univ.filter fun b => b.1 ⊂ bmin.1 ∧ 0 < y.1 b
      have hex_v0 : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ ∀ b ∈ subSupp, v0.1 ∉ b.1 := by
        by_cases hsub : subSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image subSupp (fun b => b.1.card) hsub
          have hnot_sub : ¬ (a.1 ⊆ bmax.1) := by
            intro h
            have hmem : bmax ∈ supSupp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hbmax).2.2⟩
            have hle_c := hbmin_card bmax hmem
            have hlt_c := Finset.card_lt_card (Finset.mem_filter.mp hbmax).2.1
            omega
          obtain ⟨w0, hw0a, hw0b⟩ := Finset.not_subset.mp hnot_sub
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, fun b hb hw0b' => hw0b ?_⟩
          rcases y.2.2 b bmax (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hbmax).2.2 with h1 | h2
          · exact h1 hw0b'
          · exact (Finset.eq_of_subset_of_card_le h2 (hbmax_card b hb)).symm.subset hw0b'
        · rw [Finset.not_nonempty_iff_eq_empty] at hsub
          obtain ⟨w0, hw0a⟩ := (hC a.1 a.2).1
          exact ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, fun b hb => by rw [hsub] at hb; simp at hb⟩
      obtain ⟨v0, hv0a, hv0not⟩ := hex_v0
      have hbv0_le_bv1 : baryFun C y.1 v0 ≤ baryFun C y.1 v1 := by
        simp only [baryFun]
        have hsub : (Finset.univ.filter fun b : ↥C => v0.1 ∈ b.1 ∧ 0 < y.1 b) ⊆
            (Finset.univ.filter fun b : ↥C => v1.1 ∈ b.1) := by
          intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
          rcases y.2.2 bmin b (Finset.mem_filter.mp hbmin).2.2 hb'.2 with h1 | h2
          · exact h1 hw1b
          · rcases eq_or_ssubset_of_subset h2 with heq | hss
            · rw [heq]; exact hw1b
            · exact absurd hb'.1 (hv0not b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hss, hb'.2⟩))
        calc ∑ b : ↥C with v0.1 ∈ b.1, y.1 b / (b.1.card : ℝ)
            = ∑ b : ↥C with v0.1 ∈ b.1 ∧ 0 < y.1 b, y.1 b / (b.1.card : ℝ) := by
              symm
              refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
              intro b hb hnot
              have hnotpos : ¬ (0 < y.1 b) := fun hp =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
              have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
              simp [hy0]
          _ ≤ ∑ b : ↥C with v1.1 ∈ b.1, y.1 b / (b.1.card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
      exact (minIn_le hC _ a hv0a).trans (hbv0_le_bv1.trans (le_maxOut C _ a hw1a))
    · rw [Finset.not_nonempty_iff_eq_empty] at hsup
      let allSupp : Finset ↥C := Finset.univ.filter fun b => 0 < y.1 b
      have hex_zero : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ baryFun C y.1 v0 = 0 := by
        by_cases hall : allSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image allSupp (fun b => b.1.card) hall
          have hnot_sub : ¬ (a.1 ⊆ bmax.1) := by
            intro h
            have hm : bmax ∈ supSupp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hbmax).2⟩
            rw [hsup] at hm; simp at hm
          obtain ⟨w0, hw0a, hw0b⟩ := Finset.not_subset.mp hnot_sub
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, ?_⟩
          refine Finset.sum_eq_zero fun b hb => ?_
          have hyb : y.1 b = 0 := by
            by_contra hne'
            have hpb : 0 < y.1 b := lt_of_le_of_ne (y.2.1.1 b) (Ne.symm hne')
            rcases y.2.2 b bmax hpb (Finset.mem_filter.mp hbmax).2 with h1 | h2
            · exact hw0b (h1 (Finset.mem_filter.mp hb).2)
            · have heq := Finset.eq_of_subset_of_card_le h2 (hbmax_card b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩))
              exact hw0b (heq.symm.subset (Finset.mem_filter.mp hb).2)
          simp [hyb]
        · rw [Finset.not_nonempty_iff_eq_empty] at hall
          obtain ⟨w0, hw0a⟩ := (hC a.1 a.2).1
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, ?_⟩
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnotpos : ¬ (0 < y.1 b) := fun hp => by
            have hm : b ∈ allSupp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp⟩
            rw [hall] at hm; simp at hm
          have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
          simp [hy0]
      obtain ⟨v0, hv0a, hv0z⟩ := hex_zero
      calc minIn hC (baryFun C y.1) a ≤ baryFun C y.1 v0 := minIn_le hC _ a hv0a
        _ = 0 := hv0z
        _ ≤ maxOut C (baryFun C y.1) a := zero_le_maxOut C _ a

private lemma bary_baryInv {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(activeReal C)) : baryFun C (baryInvFun hC x.1) = x.1 := by
  funext v
  obtain ⟨σ, hσC, hσsupp⟩ := x.2.2
  let S : Finset ℝ := (Finset.univ.image x.1).filter fun t => 0 < t ∧ t ≤ x.1 v
  let U : ℝ → Finset Z := fun t => (Finset.univ.filter fun u : ↥(verts C) => t ≤ x.1 u).image Subtype.val
  have hU_mem : ∀ t ∈ S, U t ∈ C := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp ht'.1
    have hUne : (U t).Nonempty :=
      ⟨u0.1, Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, le_of_eq hu0.symm⟩, rfl⟩⟩
    have hUsub : U t ⊆ σ := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact hσsupp u (lt_of_lt_of_le ht'.2.1 (Finset.mem_filter.mp hu).2)
    exact (hC σ hσC).2 (U t) hUsub hUne
  have hterm_eq : ∀ a : ↥C, baryInvFun hC x.1 a / (a.1.card : ℝ) = max 0 (minIn hC x.1 a - maxOut C x.1 a) := by
    intro a
    simp only [baryInvFun]
    have hne : (a.1.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hC a.1 a.2).1)
    exact mul_div_cancel_left₀ _ hne
  simp only [baryFun, hterm_eq]
  let A_pos : Finset ↥C := Finset.univ.filter fun a => v.1 ∈ a.1 ∧ maxOut C x.1 a < minIn hC x.1 a
  have hsum_restrict :
      (∑ a : ↥C with v.1 ∈ a.1, max 0 (minIn hC x.1 a - maxOut C x.1 a)) =
      ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) := by
    calc (∑ a : ↥C with v.1 ∈ a.1, max 0 (minIn hC x.1 a - maxOut C x.1 a))
        = ∑ a ∈ A_pos, max 0 (minIn hC x.1 a - maxOut C x.1 a) := by
          symm
          refine Finset.sum_subset (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩) ?_
          intro a ha hnot
          have hle : minIn hC x.1 a ≤ maxOut C x.1 a := by
            by_contra hlt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2, lt_of_not_ge hlt⟩)
          exact max_eq_left (sub_nonpos.mpr hle)
      _ = ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          exact max_eq_right (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp ha).2.2))
  rw [hsum_restrict]
  have hU_min : ∀ (t : ℝ) (ht : t ∈ S), minIn hC x.1 ⟨U t, hU_mem t ht⟩ = t := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp ht'.1
    refine le_antisymm ?_ ?_
    · have hu0_mem : u0.1 ∈ U t :=
        Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, le_of_eq hu0.symm⟩, rfl⟩
      calc minIn hC x.1 ⟨U t, hU_mem t ht⟩ ≤ x.1 u0 := minIn_le hC x.1 ⟨U t, hU_mem t ht⟩ hu0_mem
        _ = t := hu0
    · refine le_minIn hC x.1 ⟨U t, hU_mem t ht⟩ fun u hu => ?_
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu
      have : u' = u := Subtype.ext heq
      subst this
      exact (Finset.mem_filter.mp hu').2
  have hU_max : ∀ (t : ℝ) (ht : t ∈ S), maxOut C x.1 ⟨U t, hU_mem t ht⟩ =
      (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    refine le_antisymm ?_ ?_
    · refine maxOut_le C x.1 ⟨U t, hU_mem t ht⟩ (Finset.le_max' _ 0 (Finset.mem_insert_self _ _)) ?_
      intro u hu_not
      have hult : x.1 u < t := by
        by_contra hge
        exact hu_not (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_of_not_gt hge⟩, rfl⟩)
      by_cases hupos : 0 < x.1 u
      · refine Finset.le_max' _ (x.1 u) (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u),
          hupos, (le_of_lt hult).trans ht'.2.2⟩, hult⟩
      · have hu0 : x.1 u = 0 := le_antisymm (le_of_not_gt hupos) (x.2.1.1 u)
        rw [hu0]
        exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact zero_le_maxOut C x.1 _
      · have hy'' := Finset.mem_filter.mp hy'
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy''.1).1
        refine le_maxOut C x.1 ⟨U t, hU_mem t ht⟩ ?_
        intro hu_mem
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu_mem
        have : u' = u := Subtype.ext heq
        subst this
        exact absurd (Finset.mem_filter.mp hu').2 (not_le.mpr hy''.2)
  have hbij_sum :
      ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) =
      ∑ t ∈ S, (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) := by
    refine Finset.sum_bij (fun a _ => minIn hC x.1 a) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      obtain ⟨u0, _, hu0⟩ := exists_minIn_eq hC x.1 a
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, hu0⟩, ?_, ?_⟩
      · exact lt_of_le_of_lt (zero_le_maxOut C x.1 a) ha'.2.2
      · exact minIn_le hC x.1 a ha'.2.1
    · intro a1 ha1 a2 ha2 heq
      have ha1' := (Finset.mem_filter.mp ha1).2
      have ha2' := (Finset.mem_filter.mp ha2).2
      apply Subtype.ext
      ext w
      constructor
      · intro hw
        let u : ↥(verts C) := ⟨w, mem_verts_of_mem a1.2 hw⟩
        have hge : minIn hC x.1 a2 ≤ x.1 u := heq ▸ minIn_le hC x.1 a1 hw
        by_contra hnot
        exact absurd (hge.trans (le_maxOut C x.1 a2 hnot)) (not_le.mpr ha2'.2)
      · intro hw
        let u : ↥(verts C) := ⟨w, mem_verts_of_mem a2.2 hw⟩
        have hge : minIn hC x.1 a1 ≤ x.1 u := heq.symm ▸ minIn_le hC x.1 a2 hw
        by_contra hnot
        exact absurd (hge.trans (le_maxOut C x.1 a1 hnot)) (not_le.mpr ha1'.2)
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      let a : ↥C := ⟨U t, hU_mem t ht⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_, ?_⟩, hU_min t ht⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht'.2.2⟩, rfl⟩
      · rw [hU_min t ht, hU_max t ht, Finset.max'_lt_iff]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ht'.2.1
        · exact (Finset.mem_filter.mp hy').2
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      let t := minIn hC x.1 a
      have htS : t ∈ S := by
        obtain ⟨u0, _, hu0⟩ := exists_minIn_eq hC x.1 a
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, hu0⟩,
          lt_of_le_of_lt (zero_le_maxOut C x.1 a) ha'.2.2, minIn_le hC x.1 a ha'.2.1⟩
      have ha_eq : a = ⟨U t, hU_mem t htS⟩ := by
        apply Subtype.ext
        ext w
        constructor
        · intro hw
          exact Finset.mem_image.mpr ⟨⟨w, mem_verts_of_mem a.2 hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, minIn_le hC x.1 a hw⟩, rfl⟩
        · intro hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          by_contra hnot
          exact absurd ((Finset.mem_filter.mp hu).2.trans (le_maxOut C x.1 a hnot)) (not_le.mpr ha'.2.2)
      rw [ha_eq, hU_min t htS, hU_max t htS]
  rw [hbij_sum, sum_pred_telescope S.card S rfl (fun t ht => (Finset.mem_filter.mp ht).2.1)]
  by_cases hvpos : 0 < x.1 v
  · have hxvS : x.1 v ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), hvpos, le_rfl⟩
    refine le_antisymm ?_ (Finset.le_max' _ (x.1 v) (Finset.mem_insert_of_mem hxvS))
    refine Finset.max'_le _ _ _ fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact le_of_lt hvpos
    · exact (Finset.mem_filter.mp hyS).2.2
  · have hv0 : x.1 v = 0 := le_antisymm (le_of_not_gt hvpos) (x.2.1.1 v)
    have hS_empty : S = ∅ := by
      ext t
      simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      linarith
    rw [hS_empty, hv0]
    simp

private lemma baryInv_mem_orderReal {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(activeReal C)) : baryInvFun hC x.1 ∈ orderReal C := by
  refine ⟨⟨fun a => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _), ?_⟩, ?_⟩
  · calc ∑ a : ↥C, baryInvFun hC x.1 a
        = ∑ v : ↥(verts C), baryFun C (baryInvFun hC x.1) v := (sum_baryFun hC _).symm
      _ = ∑ v : ↥(verts C), x.1 v := by rw [bary_baryInv hC x]
      _ = 1 := x.2.1.2
  · intro a b ha hb
    by_contra hnc
    push Not at hnc
    obtain ⟨w1, hw1a, hw1b⟩ := Finset.not_subset.mp hnc.1
    obtain ⟨w2, hw2b, hw2a⟩ := Finset.not_subset.mp hnc.2
    have ha_lt : maxOut C x.1 a < minIn hC x.1 a := by
      simp only [baryInvFun] at ha
      have hpos : 0 < max 0 (minIn hC x.1 a - maxOut C x.1 a) :=
        pos_of_mul_pos_right ha (Nat.cast_nonneg _)
      by_contra hle
      have : max 0 (minIn hC x.1 a - maxOut C x.1 a) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
      linarith
    have hb_lt : maxOut C x.1 b < minIn hC x.1 b := by
      simp only [baryInvFun] at hb
      have hpos : 0 < max 0 (minIn hC x.1 b - maxOut C x.1 b) :=
        pos_of_mul_pos_right hb (Nat.cast_nonneg _)
      by_contra hle
      have : max 0 (minIn hC x.1 b - maxOut C x.1 b) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
      linarith
    let v1 : ↥(verts C) := ⟨w1, mem_verts_of_mem a.2 hw1a⟩
    let v2 : ↥(verts C) := ⟨w2, mem_verts_of_mem b.2 hw2b⟩
    have h1 : x.1 v2 < x.1 v1 :=
      lt_of_le_of_lt (le_maxOut C x.1 a hw2a) (lt_of_lt_of_le ha_lt (minIn_le hC x.1 a hw1a))
    have h2 : x.1 v1 < x.1 v2 :=
      lt_of_le_of_lt (le_maxOut C x.1 b hw1b) (lt_of_lt_of_le hb_lt (minIn_le hC x.1 b hw2b))
    linarith

private noncomputable def orderReal_homeo_activeReal {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) : ↥(orderReal C) ≃ₜ ↥(activeReal C) := by
  haveI : CompactSpace ↥(orderReal C) := compactSpace_orderReal C
  let e : ↥(orderReal C) ≃ ↥(activeReal C) :=
    { toFun := fun y => ⟨baryFun C y.1, baryFun_mem_activeReal hC y⟩
      invFun := fun x => ⟨baryInvFun hC x.1, baryInv_mem_orderReal hC x⟩
      left_inv := fun y => Subtype.ext (baryInv_bary hC y)
      right_inv := fun x => Subtype.ext (bary_baryInv hC x) }
  have hcont : Continuous e := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).div_const _
  exact hcont.homeoOfEquivCompactToT2 (f := e)

/-! ### Part 2: Elementary simplicial collapse induces a homotopy equivalence -/

private lemma isSimpComplex_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma orderReal_hequiv_of_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (hτσ : τ ⊂ σ) (hcard : σ.card = τ.card + 1)
    (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(orderReal C) ↥(orderReal ((C.erase σ).erase τ))) := by
  let C' := (C.erase σ).erase τ
  have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτσ hfree
  have hC'sub : C' ⊆ C := fun s hs => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  have hverts_sub : verts C' ⊆ verts C := by
    intro w hw
    obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp hw
    exact mem_verts_of_mem (hC'sub hs) hws
  -- Realization of C' inside verts C
  let subReal : Set (↥(verts C) → ℝ) :=
    {x | x ∈ stdSimplex ℝ ↥(verts C) ∧ ∃ ρ ∈ C', ∀ u : ↥(verts C), 0 < x u → u.1 ∈ ρ}
  have hsub_homeo : ↥subReal ≃ₜ ↥(activeReal C') :=
    { toFun := fun x => ⟨fun u => x.1 ⟨u.1, hverts_sub u.2⟩, by
        refine ⟨⟨fun u => x.2.1.1 _, ?_⟩, ?_⟩
        · have hzero : ∀ u : ↥(verts C), u.1 ∉ verts C' → x.1 u = 0 := by
            intro u hu
            obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
            by_contra hne
            exact hu (mem_verts_of_mem hρ (hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))))
          have hbij : ∑ u : ↥(verts C'), x.1 ⟨u.1, hverts_sub u.2⟩ =
              ∑ u : ↥(verts C) with u.1 ∈ verts C', x.1 u := by
            refine Finset.sum_bij (fun u _ => ⟨u.1, hverts_sub u.2⟩) ?_ ?_ ?_ ?_
            · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
            · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (fun z : ↥(verts C) => z.1) h)
            · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hbij]
          calc ∑ u : ↥(verts C) with u.1 ∈ verts C', x.1 u
              = ∑ u : ↥(verts C), x.1 u :=
                Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu =>
                  hzero u (fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
            _ = 1 := x.2.1.2
        · obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
          exact ⟨ρ, hρ, fun u hu => hsupp ⟨u.1, hverts_sub u.2⟩ hu⟩⟩
      invFun := fun y => ⟨fun u => if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0, by
        refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
        · dsimp only
          split_ifs with h
          · exact y.2.1.1 ⟨u.1, h⟩
          · exact le_rfl
        · calc ∑ u : ↥(verts C), (if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0)
              = ∑ u : ↥(verts C) with u.1 ∈ verts C', (if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0) :=
                (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => by
                  have hnot : u.1 ∉ verts C' := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
                  simp [hnot]).symm
            _ = ∑ u : ↥(verts C'), y.1 u := by
                symm
                refine Finset.sum_bij (fun u _ => ⟨u.1, hverts_sub u.2⟩) ?_ ?_ ?_ ?_
                · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
                · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (fun z : ↥(verts C) => z.1) h)
                · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
                · intro u _; simp [u.2]
            _ = 1 := y.2.1.2
        · obtain ⟨ρ, hρ, hsupp⟩ := y.2.2
          refine ⟨ρ, hρ, fun u hu => ?_⟩
          by_cases h : u.1 ∈ verts C'
          · simp only [dif_pos h] at hu
            exact hsupp ⟨u.1, h⟩ hu
          · simp only [dif_neg h] at hu
            exact absurd hu (lt_irrefl 0)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext u
        dsimp only
        split_ifs with h
        · rfl
        · obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
          symm
          by_contra hne
          exact h (mem_verts_of_mem hρ (hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))))
      right_inv := fun y => by apply Subtype.ext; funext u; simp [u.2]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
        exact (continuous_apply (⟨u.1, hverts_sub u.2⟩ : ↥(verts C))).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
        by_cases h : u.1 ∈ verts C'
        · simp only [dif_pos h]
          exact (continuous_apply (⟨u.1, h⟩ : ↥(verts C'))).comp continuous_subtype_val
        · simp only [dif_neg h]
          exact continuous_const }
  -- Extract unique vertex v in sigma \ tau
  have hsdiff_card : (σ \ τ).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hτσ.subset]; omega
  obtain ⟨v, hv_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hv_mem : v ∈ σ \ τ := hv_sdiff ▸ Finset.mem_singleton_self v
  have hvσ : v ∈ σ := (Finset.mem_sdiff.mp hv_mem).1
  have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv_mem).2
  have hσ_eq : σ = insert v τ := by
    ext w
    simp only [Finset.mem_insert]
    constructor
    · intro hw
      by_cases hwτ : w ∈ τ
      · exact Or.inr hwτ
      · left
        have : w ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hw, hwτ⟩
        rw [hv_sdiff] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | hwτ)
      · exact hvσ
      · exact hτσ.subset hwτ
  have hτne : τ.Nonempty := (hC τ hτ).1
  let τV : Finset ↥(verts C) := Finset.univ.filter fun u => u.1 ∈ τ
  have hτVne : τV.Nonempty := by
    obtain ⟨w, hw⟩ := hτne
    exact ⟨⟨w, mem_verts_of_mem hτ hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hτVcard : τV.card = τ.card := by
    refine Finset.card_bij (fun (u : ↥(verts C)) _ => u.1) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, mem_verts_of_mem hτ hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  let vV : ↥(verts C) := ⟨v, mem_verts_of_mem hσ hvσ⟩
  -- Continuous minimum over tau
  let mFun : ↥(activeReal C) → ℝ := fun x => τV.inf' hτVne (fun u => x.1 u)
  have hmFun_cont : Continuous mFun := by
    have hall : ∀ s : Finset ↥(verts C), ∀ hs : s.Nonempty,
        Continuous fun x : ↥(activeReal C) => s.inf' hs fun u => x.1 u := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · have heq : (fun x : ↥(activeReal C) => (insert a s).inf' (Finset.insert_nonempty a s) fun u => x.1 u) =
              fun x => min (x.1 a) (s.inf' hs fun u => x.1 u) := by
            funext x; exact Finset.inf'_insert hs (fun u => x.1 u)
          rw [heq]
          exact ((continuous_apply a).comp continuous_subtype_val).min (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          have heq : (fun x : ↥(activeReal C) => (insert a (∅ : Finset ↥(verts C))).inf' (Finset.insert_nonempty a ∅) fun u => x.1 u) =
              fun x => x.1 a := by
            funext x
            exact Finset.inf'_singleton (f := fun u : ↥(verts C) => x.1 u)
          rw [heq]
          exact (continuous_apply a).comp continuous_subtype_val
    exact hall τV hτVne
  have hm_nonneg : ∀ x : ↥(activeReal C), 0 ≤ mFun x := fun x =>
    Finset.le_inf' _ _ fun u _ => x.2.1.1 u
  have hm_le : ∀ x : ↥(activeReal C), ∀ u : ↥(verts C), u.1 ∈ τ → mFun x ≤ x.1 u := fun x u hu =>
    Finset.inf'_le (fun u => x.1 u) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
  -- Deformation retraction formula H(t, x)
  let Hval : unitInterval × ↥(activeReal C) → ↥(verts C) → ℝ := fun p u =>
    if u.1 ∈ τ then p.2.1 u - (p.1 : ℝ) * mFun p.2
    else if u.1 = v then p.2.1 u + (p.1 : ℝ) * (τ.card : ℝ) * mFun p.2
    else p.2.1 u
  have hH_mem : ∀ p : unitInterval × ↥(activeReal C), Hval p ∈ activeReal C := by
    intro ⟨t, x⟩
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
    · dsimp only [Hval]
      split_ifs with h1 h2
      · have hle : (t : ℝ) * mFun x ≤ mFun x := mul_le_of_le_one_left (hm_nonneg x) ht1
        linarith [hm_le x u h1]
      · have hmul : 0 ≤ (t : ℝ) * (τ.card : ℝ) * mFun x :=
          mul_nonneg (mul_nonneg ht0 (Nat.cast_nonneg _)) (hm_nonneg x)
        linarith [x.2.1.1 u]
      · exact x.2.1.1 u
    · have hsum_split :
          (∑ u : ↥(verts C), Hval (t, x) u) =
          (∑ u : ↥(verts C), x.1 u) +
          (∑ u : ↥(verts C),
            if u.1 ∈ τ then -((t : ℝ) * mFun x)
            else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Hval]
        split_ifs <;> ring
      rw [hsum_split, x.2.1.2]
      have hzero_delta :
          (∑ u : ↥(verts C),
            if u.1 ∈ τ then -((t : ℝ) * mFun x)
            else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
            else 0) = 0 := by
        have hdisj : Disjoint τV ({vV} : Finset ↥(verts C)) := by
          rw [Finset.disjoint_singleton_right]
          intro h
          exact hvτ (Finset.mem_filter.mp h).2
        have hsub_zero : ∀ u : ↥(verts C), u ∉ τV ∪ {vV} →
            (if u.1 ∈ τ then -((t : ℝ) * mFun x)
             else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
             else 0) = 0 := by
          intro u hu
          have h1 : u.1 ∉ τ := fun h => hu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
          have h2 : u.1 ≠ v := fun h => hu (Finset.mem_union_right _ (Finset.mem_singleton.mpr (Subtype.ext h)))
          simp [h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ (τV ∪ {vV})) (fun u _ hu => hsub_zero u hu)]
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
        have hs1 : ∑ u ∈ τV,
            (if u.1 ∈ τ then -((t : ℝ) * mFun x)
             else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
             else 0) = -((τ.card : ℝ) * ((t : ℝ) * mFun x)) := by
          calc ∑ u ∈ τV, (if u.1 ∈ τ then -((t : ℝ) * mFun x)
                else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x else 0)
              = ∑ _u ∈ τV, -((t : ℝ) * mFun x) := by
                refine Finset.sum_congr rfl fun u hu => ?_
                rw [if_pos (Finset.mem_filter.mp hu).2]
            _ = (τV.card : ℝ) * -((t : ℝ) * mFun x) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = -((τ.card : ℝ) * ((t : ℝ) * mFun x)) := by rw [hτVcard]; ring
        rw [hs1, if_neg hvτ, if_pos rfl]
        ring
      rw [hzero_delta, add_zero]
    · by_cases hm0 : mFun x = 0
      · have heq : Hval (t, x) = x.1 := by
          funext u; dsimp only [Hval]; rw [hm0]; split_ifs <;> ring
        rw [heq]; exact x.2.2
      · have hmpos : 0 < mFun x := lt_of_le_of_ne (hm_nonneg x) (Ne.symm hm0)
        obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
        have hτρ : τ ⊆ ρ := fun w hw =>
          hρsupp ⟨w, mem_verts_of_mem hτ hw⟩ (lt_of_lt_of_le hmpos (hm_le x ⟨w, mem_verts_of_mem hτ hw⟩ hw))
        have hρ_le_σ : ρ ⊆ σ := by
          rcases eq_or_ssubset_of_subset hτρ with rfl | hss
          · exact hτσ.subset
          · rw [hfree ρ hρC hss]
        refine ⟨σ, hσ, fun u hu => ?_⟩
        dsimp only [Hval] at hu
        split_ifs at hu with h1 h2
        · exact hτσ.subset h1
        · rw [h2]; exact hvσ
        · exact hρ_le_σ (hρsupp u hu)
  have hH_one_mem : ∀ x : ↥(activeReal C), Hval (1, x) ∈ subReal := by
    intro x
    have hact := hH_mem (1, x)
    refine ⟨hact.1, ?_⟩
    by_cases hm0 : mFun x = 0
    · have heq : Hval (1, x) = x.1 := by
        funext u; dsimp only [Hval]; rw [hm0]; split_ifs <;> ring
      rw [heq]
      obtain ⟨u0, hu0, hxu0⟩ := Finset.exists_mem_eq_inf' hτVne (fun u => x.1 u)
      have hxu0_zero : x.1 u0 = 0 := by
        have : mFun x = x.1 u0 := hxu0
        linarith
      obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
      let ρ' : Finset Z := ρ.erase u0.1
      have hρ'sub : ρ' ⊆ ρ := Finset.erase_subset _ _
      have hρ'supp : ∀ u : ↥(verts C), 0 < x.1 u → u.1 ∈ ρ' := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, hρsupp u hu⟩
        intro heq'
        have : u = u0 := Subtype.ext heq'
        subst this
        linarith
      have hρ'ne : ρ'.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hz : ∀ u : ↥(verts C), x.1 u = 0 := by
          intro u; by_contra hne
          have hmem := hρ'supp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))
          rw [h] at hmem; simp at hmem
        have hsum : ∑ u : ↥(verts C), x.1 u = 0 := Finset.sum_eq_zero fun u _ => hz u
        linarith [x.2.1.2]
      have hρ'C : ρ' ∈ C := (hC ρ hρC).2 ρ' hρ'sub hρ'ne
      have hu0τ : u0.1 ∈ τ := (Finset.mem_filter.mp hu0).2
      have hρ'ne_τ : ρ' ≠ τ := fun h => (Finset.notMem_erase u0.1 ρ) (show u0.1 ∈ ρ' from h.symm ▸ hu0τ)
      have hρ'ne_σ : ρ' ≠ σ := fun h => (Finset.notMem_erase u0.1 ρ) (show u0.1 ∈ ρ' from h.symm ▸ hτσ.subset hu0τ)
      exact ⟨ρ', Finset.mem_erase.mpr ⟨hρ'ne_τ, Finset.mem_erase.mpr ⟨hρ'ne_σ, hρ'C⟩⟩, hρ'supp⟩
    · have hmpos : 0 < mFun x := lt_of_le_of_ne (hm_nonneg x) (Ne.symm hm0)
      obtain ⟨u0, hu0, hxu0⟩ := Finset.exists_mem_eq_inf' hτVne (fun u => x.1 u)
      have hu0τ : u0.1 ∈ τ := (Finset.mem_filter.mp hu0).2
      have hxu0_eq : x.1 u0 = mFun x := hxu0.symm
      let σ' : Finset Z := σ.erase u0.1
      have hσ'sub : σ' ⊆ σ := Finset.erase_subset _ _
      have hσ'ne : σ'.Nonempty := ⟨v, Finset.mem_erase.mpr ⟨fun h => hvτ (h ▸ hu0τ), hvσ⟩⟩
      have hσ'C : σ' ∈ C := (hC σ hσ).2 σ' hσ'sub hσ'ne
      have hσ'ne_τ : σ' ≠ τ := fun h => hvτ (h ▸ Finset.mem_erase.mpr ⟨fun h' => hvτ (h' ▸ hu0τ), hvσ⟩)
      have hσ'ne_σ : σ' ≠ σ := by
        intro h
        have hmem : u0.1 ∈ σ' := h.symm ▸ hτσ.subset hu0τ
        exact Finset.notMem_erase u0.1 σ hmem
      refine ⟨σ', Finset.mem_erase.mpr ⟨hσ'ne_τ, Finset.mem_erase.mpr ⟨hσ'ne_σ, hσ'C⟩⟩, ?_⟩
      intro u hu
      have hmem_σ : u.1 ∈ σ := by
        obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
        have hτρ : τ ⊆ ρ := fun w hw =>
          hρsupp ⟨w, mem_verts_of_mem hτ hw⟩ (lt_of_lt_of_le hmpos (hm_le x ⟨w, mem_verts_of_mem hτ hw⟩ hw))
        have hρ_le_σ : ρ ⊆ σ := by
          rcases eq_or_ssubset_of_subset hτρ with rfl | hss
          · exact hτσ.subset
          · rw [hfree ρ hρC hss]
        dsimp only [Hval] at hu
        split_ifs at hu with h1 h2
        · exact hτσ.subset h1
        · rw [h2]; exact hvσ
        · exact hρ_le_σ (hρsupp u hu)
      refine Finset.mem_erase.mpr ⟨?_, hmem_σ⟩
      intro hu_eq
      have : u = u0 := Subtype.ext hu_eq
      subst this
      dsimp only [Hval] at hu
      rw [if_pos hu0τ, hxu0_eq] at hu
      simp at hu
  have hH_cont : Continuous fun p : unitInterval × ↥(activeReal C) => (⟨Hval p, hH_mem p⟩ : ↥(activeReal C)) := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    dsimp only [Hval]
    split_ifs
    · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)).sub
        ((continuous_subtype_val.comp continuous_fst).mul (hmFun_cont.comp continuous_snd))
    · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)).add
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (hmFun_cont.comp continuous_snd))
    · exact (continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)
  let rMap : C(↥(activeReal C), ↥subReal) :=
    ⟨fun x => ⟨Hval (1, x), hH_one_mem x⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (hH_cont.comp (continuous_const.prodMk continuous_id))) _⟩
  let iMap : C(↥subReal, ↥(activeReal C)) :=
    ⟨fun y => ⟨y.1, y.2.1, by obtain ⟨ρ, hρ, hsupp⟩ := y.2.2; exact ⟨ρ, hC'sub hρ, hsupp⟩⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have hm_zero_of_subReal : ∀ y : ↥subReal, mFun (iMap y) = 0 := by
    intro y
    obtain ⟨ρ, hρC', hρsupp⟩ := y.2.2
    have hnot_sub : ¬ (τ ⊆ ρ) := by
      intro hsub
      have hρC : ρ ∈ C := hC'sub hρC'
      rcases eq_or_ssubset_of_subset hsub with rfl | hss
      · exact (Finset.mem_erase.mp hρC').1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hρC').2).1 (hfree ρ hρC hss)
    obtain ⟨w, hwτ, hwρ⟩ := Finset.not_subset.mp hnot_sub
    let uw : ↥(verts C) := ⟨w, mem_verts_of_mem hτ hwτ⟩
    have hyw : y.1 uw = 0 := by
      by_contra hne
      exact hwρ (hρsupp uw (lt_of_le_of_ne (y.2.1.1 uw) (Ne.symm hne)))
    refine le_antisymm ?_ (hm_nonneg _)
    calc mFun (iMap y) ≤ (iMap y).1 uw := hm_le (iMap y) uw hwτ
      _ = 0 := hyw
  have hri : rMap.comp iMap = ContinuousMap.id ↥subReal := by
    ext y u
    change Hval (1, iMap y) u = y.1 u
    dsimp only [Hval]
    rw [hm_zero_of_subReal y]
    change (if u.1 ∈ τ then y.1 u - (1 : unitInterval) * 0
      else if u.1 = v then y.1 u + (1 : unitInterval) * (τ.card : ℝ) * 0 else y.1 u) = y.1 u
    split_ifs <;> ring
  have hir : ContinuousMap.Homotopy (ContinuousMap.id ↥(activeReal C)) (iMap.comp rMap) :=
    { toContinuousMap := ⟨fun p => ⟨Hval p, hH_mem p⟩, hH_cont⟩
      map_zero_left := fun x => by
        apply Subtype.ext; funext u
        dsimp only [Hval]; split_ifs <;> simp
      map_one_left := fun x => by
        apply Subtype.ext; funext u; rfl }
  have hact_hequiv : ContinuousMap.HomotopyEquiv ↥(activeReal C) ↥subReal :=
    { toFun := rMap
      invFun := iMap
      left_inv := ⟨hir.symm⟩
      right_inv := by rw [hri] }
  let e1 : ↥(orderReal C) ≃ₜ ↥(activeReal C) := orderReal_homeo_activeReal hC
  let e2 : ↥(activeReal C') ≃ₜ ↥(orderReal C') := (orderReal_homeo_activeReal hC').symm
  exact ⟨(e1.toHomotopyEquiv.trans hact_hequiv).trans (hsub_homeo.toHomotopyEquiv.trans e2.toHomotopyEquiv)⟩

private lemma contractible_of_simpleEquiv {Z Y : Type} [Fintype Z] [Fintype Y]
    {F : Finset (Finset Z)} {K : Finset (Finset Y)}
    (hF : IsSimpComplex F) (hK : IsSimpComplex K)
    (hcontrF : ContractibleSpace ↥(simpReal F))
    (hKF : ∀ P : ∀ {W : Type}, Finset (Finset W) → Prop,
      (∀ {W U : Type} {C : Finset (Finset W)} {D : Finset (Finset U)} (e : C ≃ D),
        (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
      (∀ {W : Type} {C : Finset (Finset W)} (σ τ),
        (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
        σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
        (P C ↔ P ((C.erase σ).erase τ))) →
      P K → P F) :
    ContractibleSpace ↥(simpReal K) := by
  by_contra hnotK
  have hnot_ordK : ¬ ContractibleSpace ↥(orderReal K) := by
    intro hc
    apply hnotK
    exact (((simpReal_homeo_activeReal K).trans (orderReal_homeo_activeReal hK).symm).contractibleSpace_iff).mpr hc
  have hnot_ordF : ¬ ContractibleSpace ↥(orderReal F) :=
    hKF (fun {W} C => ¬ ContractibleSpace ↥(orderReal C))
      (fun {W U} {C} {D} e he hnotC hD =>
        hnotC (((orderReal_homeo_of_facePosetIso e he).contractibleSpace_iff).mpr hD))
      (fun {W} {C} σ τ hC hσ hτ hτσ hcard hfree => by
        obtain ⟨heq⟩ := orderReal_hequiv_of_collapse hC hσ hτ hτσ hcard hfree
        exact not_congr heq.contractibleSpace_iff)
      hnot_ordK
  apply hnot_ordF
  exact (((orderReal_homeo_activeReal hF).trans (simpReal_homeo_activeReal F).symm).contractibleSpace_iff).mpr hcontrF

/-! ### Part 3: Pinch maps, degree matrix extraction, and linear algebra -/

private noncomputable def mkHpf (n r1 r2 m : ℕ)
    (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1)))
    (hSf : ∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧
      σ.image (f j) ∈ univ.filter fun s : Finset (Option (Fin r1 × Fin (n + 1))) =>
        s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1)
    (i : Fin r1) (j : Fin r2) :
    C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : Option (Fin (n + 1)) → ℝ | x ∈ stdSimplex ℝ (Option (Fin (n + 1))) ∧ ∃ a, x a = 0}) :=
  ⟨fun x =>
    let q : Fin (n + 1) → ℝ := fun k => ∑ u with f j u = some (i, k), x.1 u
    ⟨fun | none => 1 - ∑ k : Fin (n + 1), q k | some k => q k, by
      have hq_nonneg : ∀ k : Fin (n + 1), 0 ≤ q k := fun k =>
        Finset.sum_nonneg fun u _ => x.2.1.1 u
      have hq_sum_le : ∑ k : Fin (n + 1), q k ≤ 1 := by
        let T : Finset (Fin m) := Finset.univ.filter fun u => ∃ k : Fin (n + 1), f j u = some (i, k)
        have hpart : ∑ k : Fin (n + 1), q k = ∑ u ∈ T, x.1 u := by
          have h1 : ∀ k : Fin (n + 1), q k = ∑ u ∈ T with f j u = some (i, k), x.1 u := by
            intro k
            dsimp only [q]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext u
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; exact ⟨⟨k, h⟩, h⟩
            · rintro ⟨_, h⟩; exact h
          simp_rw [h1]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => match f j u with
            | some (_, k) => k | none => 0) (s := T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨k', hk'⟩, hu⟩
            rw [hu]
            exact ⟨⟨k, rfl⟩, rfl⟩
          · rintro ⟨⟨k', hk'⟩, hk⟩
            rw [hk'] at hk
            subst hk
            exact ⟨⟨k', hk'⟩, hk'⟩
        rw [hpart, ← x.2.1.2]
        exact Finset.sum_le_univ_sum_of_nonneg x.2.1.1
      refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
      · cases a with
        | none => linarith
        | some k => exact hq_nonneg k
      · rw [Fintype.sum_option]; ring
      · obtain ⟨σ, hσS, hsupp⟩ := x.2.2
        have hW := (Finset.mem_filter.mp (hSf j σ hσS).2.2).2
        by_cases hall : ∀ k : Fin (n + 1), some (i, k) ∈ σ.image (f j)
        · refine ⟨none, ?_⟩
          have hsub : (Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1)))) ⊆
              σ.image (f j) := by
            intro v hv
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
            exact hall k
          have hcard_img : (Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1)))).card =
              n + 1 := by
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
            simp
          have heq_img : σ.image (f j) =
              Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1))) :=
            (Finset.eq_of_subset_of_card_le hsub (hcard_img.symm ▸ hW.2.1)).symm
          have hsum_one : ∑ k : Fin (n + 1), q k = 1 := by
            let T : Finset (Fin m) := Finset.univ.filter fun u => ∃ k : Fin (n + 1), f j u = some (i, k)
            have hpart : ∑ k : Fin (n + 1), q k = ∑ u ∈ T, x.1 u := by
              have h1 : ∀ k : Fin (n + 1), q k = ∑ u ∈ T with f j u = some (i, k), x.1 u := by
                intro k; dsimp only [q]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext u; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => ⟨⟨k, h⟩, h⟩, fun h => h.2⟩
              simp_rw [h1]
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => match f j u with
                | some (_, k) => k | none => 0) (s := T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ (fun _ _ => rfl)
              ext u; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨k', hk'⟩, hu⟩; rw [hu]; exact ⟨⟨k, rfl⟩, rfl⟩
              · rintro ⟨⟨k', hk'⟩, hk⟩; rw [hk'] at hk; subst hk; exact ⟨⟨k', hk'⟩, hk'⟩
            rw [hpart, ← x.2.1.2]
            refine Finset.sum_subset (Finset.subset_univ _) fun u _ huT => ?_
            by_contra hne
            have huσ : u ∈ σ := hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))
            have hfu : f j u ∈ σ.image (f j) := Finset.mem_image_of_mem _ huσ
            rw [heq_img] at hfu
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hfu
            exact huT (Finset.mem_filter.mpr ⟨Finset.mem_univ u, k, hk.symm⟩)
          linarith
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          refine ⟨some k, ?_⟩
          dsimp only [q]
          refine Finset.sum_eq_zero fun u hu => ?_
          by_contra hne
          have huσ : u ∈ σ := hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))
          exact hk (Finset.mem_image.mpr ⟨u, huσ, (Finset.mem_filter.mp hu).2⟩)⟩, by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    cases a with
    | none =>
      exact continuous_const.sub (continuous_finsetSum Finset.univ fun k _ =>
        continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_subtype_val)
    | some k =>
      exact continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_subtype_val⟩

private lemma int_end_eq_zsmul (φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :
    φ = (φ.hom (1 : ℤ)) • 𝟙 (ModuleCat.of ℤ ℤ) := by
  apply ModuleCat.hom_ext
  ext
  simp

private lemma eq_of_bijective_mulVec {r1 r2 : ℕ} (A : Matrix (Fin r1) (Fin r2) ℤ)
    (hbij : Function.Bijective (Matrix.mulVec A)) : r2 = r1 := by
  let e : (Fin r2 → ℤ) ≃ₗ[ℤ] (Fin r1 → ℤ) := LinearEquiv.ofBijective (Matrix.mulVecLin A) hbij
  have h := e.finrank_eq
  simpa [Module.finrank_fin_fun] using h

private lemma isUnit_det_of_bijective_mulVec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (hbij : Function.Bijective (Matrix.mulVec A)) : IsUnit A.det := by
  let e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) := LinearEquiv.ofBijective (Matrix.mulVecLin A) hbij
  let B : Matrix (Fin r) (Fin r) ℤ := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hBv : B *ᵥ v = e.symm v := by
      simp [B]
    rw [hBv]
    exact e.apply_symm_apply v
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩

private lemma isSimpComplex_KModel2 (n r1 r2 m : ℕ)
    (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1))) :
    let V := Option (Fin r1 × Fin (n + 1))
    let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
      ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    let K := univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
      (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
        s ⊆ insert (inr (j, none)) (σ.image g) ∨
        ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
    IsSimpComplex K := by
  intro V W K s hs
  rw [Finset.mem_filter] at hs
  refine ⟨hs.2.1, fun t hts ht => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ t, ht, ?_⟩
  rcases hs.2.2 with hW | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
  · left
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hW
    rw [Finset.mem_filter] at hw
    let w' := w.filter fun v => inl v ∈ t
    have hw'img : w'.image inl = t := by
      ext x
      simp only [Finset.mem_image, w', Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx)
        exact ⟨v, ⟨hv, hx⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨w', ?_, hw'img⟩
    rw [Finset.mem_filter]
    have hw'sub : w' ⊆ w := Finset.filter_subset _ _
    refine ⟨Finset.mem_univ _, ?_, (Finset.card_le_card hw'sub).trans hw.2.2.1,
      fun a b ha hb => hw.2.2.2 a b (hw'sub ha) (hw'sub hb)⟩
    obtain ⟨x, hx⟩ := ht
    rw [← hw'img] at hx
    obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
    exact ⟨v, hv⟩
  · exact Or.inr ⟨j, σ, hσ, Or.inl (hts.trans hcone)⟩
  · exact Or.inr ⟨j, σ, hσ, Or.inr ⟨k, hts.trans hcyl⟩⟩

/-! ### Part 4: The three hypotheses and main reduction theorem -/

/-- H1: Simplicial cell trading from a contractible finite simplicial complex F to a 2-stage
    (n, n+1)-attaching model K(n, r1, r2, m, S, f) with n >= 2. -/
def H1 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ (Fin N) ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ} →
    ∃ (n r1 r2 m : ℕ) (S : Fin r2 → Finset (Finset (Fin m)))
      (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1))),
      2 ≤ n ∧
      let O := Option (Fin (n + 1))
      let V := Option (Fin r1 × Fin (n + 1))
      let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
        ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
      let K := univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
        (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
          s ⊆ insert (inr (j, none)) (σ.image g) ∨
          ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
      let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
      let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
      (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) ∧
      (∃ (ψ : Fin r2 → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)),
        (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧
        (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
        (∀ j, Bijective (hΨ j))) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
          (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ),
          (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
          (P C ↔ P ((C.erase σ).erase τ))) →
        P K → P F

/-- H2: The n-th integral singular homology of the boundary B = dDelta^{n+1} is Z for n >= 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let B := {x : Option (Fin (n + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥B) ≅
      ModuleCat.of ℤ ℤ)

/-- H3: For a contractible 2-stage (n, n+1)-attaching complex K(n, r1, r2, m, S, f) with n >= 2,
    the cellular boundary matrix A : Matrix (Fin r1) (Fin r2) Z induces a bijection
    Matrix.mulVec A : (Fin r2 -> Z) -> (Fin r1 -> Z). -/
def H3 : Prop :=
  ∀ (n r1 r2 m : ℕ) (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1)))
    (A : Matrix (Fin r1) (Fin r2) ℤ),
    2 ≤ n →
    let O := Option (Fin (n + 1))
    let V := Option (Fin r1 × Fin (n + 1))
    let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
      ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    let K := univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
      (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
        s ⊆ insert (inr (j, none)) (σ.image g) ∨
        ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
    let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
    let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
    let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
    (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) →
    (∃ (ψ : Fin r2 → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : Fin r1 → ∀ j, C(↥(R j), ↥B)),
      (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧
      (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
      (∀ j, Bijective (hΨ j)) ∧
      (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
        (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
      ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = A i j • Hn.map (TopCat.ofHom (hΨ j))) →
    ContractibleSpace ↥{x : (V ⊕ Fin r2 × Option (Fin m)) → ℝ |
      x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ} →
    Function.Bijective (Matrix.mulVec A)

theorem main : H1 → H2 → H3 → OMA.R_mo_361723_R1_H4_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_mo_361723_R1_H4_R1.H1
  intro X _ G F hF hcontr
  -- Reindex X to Fin N via Fintype.equivFin X
  let N := Fintype.card X
  let eX : X ≃ Fin N := Fintype.equivFin X
  let F' : Finset (Finset (Fin N)) := F.image (Finset.image eX)
  have hF_simp : IsSimpComplex F := by
    intro s hs
    have hs' := (hF s).mp hs
    exact ⟨hs'.1, fun t hts ht => (hF t).mpr ⟨ht, hs'.2.subset (Finset.coe_subset.mpr hts)⟩⟩
  have hF'_simp : IsSimpComplex F' := by
    intro s hs
    obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(hF_simp s0 hs0).1.image eX, fun t hts ht => ?_⟩
    let t0 : Finset X := t.image eX.symm
    have ht0_sub : t0 ⊆ s0 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨x', hx', hxy⟩ := Finset.mem_image.mp (hts hy)
      rw [← hxy, Equiv.symm_apply_apply]; exact hx'
    have ht0_img : t0.image eX = t := by
      ext y; simp [t0, Finset.mem_image]
    exact Finset.mem_image.mpr ⟨t0, (hF_simp s0 hs0).2 t0 ht0_sub (ht.image _), ht0_img⟩
  -- Face-poset isomorphism between F' and F
  let eF : ↥F' ≃ ↥F :=
    { toFun := fun s => ⟨s.1.image eX.symm, by
        obtain ⟨s0, hs0, hs0eq⟩ := Finset.mem_image.mp s.2
        have : s.1.image eX.symm = s0 := by
          rw [← hs0eq]; ext x; simp [Finset.mem_image]
        rw [this]; exact hs0⟩
      invFun := fun s => ⟨s.1.image eX, Finset.mem_image_of_mem _ s.2⟩
      left_inv := fun s => by apply Subtype.ext; ext y; simp [Finset.mem_image]
      right_inv := fun s => by apply Subtype.ext; ext x; simp [Finset.mem_image] }
  have heF : ∀ a b : ↥F', a.1 ⊆ b.1 ↔ (eF a).1 ⊆ (eF b).1 := by
    intro a b
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨y, h hy, rfl⟩
    · intro h y hy
      have hx : eX.symm y ∈ (eF b).1 := h (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      obtain ⟨y', hy', hy'eq⟩ := Finset.mem_image.mp hx
      have : y' = y := eX.symm.injective hy'eq
      exact this ▸ hy'
  -- Transport ContractibleSpace from cliqueRealization G to simpReal F'
  have hcontrF : ContractibleSpace ↥(simpReal F) := by
    rw [← cliqueRealization_eq_simpReal G F hF]
    exact hcontr
  have hcontrF' : ContractibleSpace ↥(simpReal F') := by
    have he1 : ↥(simpReal F') ≃ₜ ↥(orderReal F') :=
      (simpReal_homeo_activeReal F').trans (orderReal_homeo_activeReal hF'_simp).symm
    have he2 : ↥(orderReal F') ≃ₜ ↥(orderReal F) := orderReal_homeo_of_facePosetIso eF heF
    have he3 : ↥(orderReal F) ≃ₜ ↥(simpReal F) :=
      (orderReal_homeo_activeReal hF_simp).trans (simpReal_homeo_activeReal F).symm
    exact ((he1.trans (he2.trans he3)).contractibleSpace_iff).mpr hcontrF
  -- Step 1: Apply H1 (simplicial cell trading) to F'
  obtain ⟨n, r1, r2, m, S, f, hn2, hSf, ⟨ψ, hΨ, hψ0, hΨeq, hΨbij⟩, hKF'⟩ := h1 N F' hF'_simp hcontrF'
  let O := Option (Fin (n + 1))
  let V := Option (Fin r1 × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let K := univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
    (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ O ∧ ∃ a, x a = 0}
  let R := fun j : Fin r2 => {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  -- Step 2: Propagate ContractibleSpace from F' to K
  have hK_simp : IsSimpComplex K := isSimpComplex_KModel2 n r1 r2 m S f
  have hcontrK : ContractibleSpace ↥(simpReal K) :=
    contractible_of_simpleEquiv hF'_simp hK_simp hcontrF' hKF'
  -- Step 3: Construct pinch maps hpf i j and extract degree matrix A using H2
  let hpf : ∀ (i : Fin r1) (j : Fin r2), C(↥(R j), ↥B) := mkHpf n r1 r2 m S f hSf
  obtain ⟨eB⟩ := h2 n hn2
  let hΨ_homeo : ∀ j : Fin r2, ↥(R j) ≃ₜ ↥B := fun j => by
    haveI : CompactSpace ↥(R j) := compactSpace_simpReal (S j)
    exact (hΨ j).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (hΨ j) (hΨbij j))
  have hΨ_homeo_apply : ∀ (j : Fin r2) (x : ↥(R j)), hΨ_homeo j x = hΨ j x := fun _ _ => rfl
  let gMap : ∀ (i : Fin r1) (j : Fin r2), C(↥B, ↥B) := fun i j =>
    (hpf i j).comp ⟨(hΨ_homeo j).symm, (hΨ_homeo j).symm.continuous⟩
  let A : Matrix (Fin r1) (Fin r2) ℤ := fun i j =>
    (eB.inv ≫ Hn.map (TopCat.ofHom (gMap i j)) ≫ eB.hom).hom (1 : ℤ)
  have hdegA : ∀ (i : Fin r1) (j : Fin r2),
      Hn.map (TopCat.ofHom (hpf i j)) = A i j • Hn.map (TopCat.ofHom (hΨ j)) := by
    intro i j
    let φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
      eB.inv ≫ Hn.map (TopCat.ofHom (gMap i j)) ≫ eB.hom
    have hφ : φ = A i j • 𝟙 (ModuleCat.of ℤ ℤ) := int_end_eq_zsmul φ
    have hg_hom : Hn.map (TopCat.ofHom (gMap i j)) = A i j • 𝟙 (Hn.obj (TopCat.of ↥B)) := by
      calc Hn.map (TopCat.ofHom (gMap i j))
          = eB.hom ≫ φ ≫ eB.inv := by simp [φ, Category.assoc]
        _ = eB.hom ≫ (A i j • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ eB.inv := by rw [hφ]
        _ = A i j • (eB.hom ≫ 𝟙 (ModuleCat.of ℤ ℤ) ≫ eB.inv) := by
            simp
        _ = A i j • 𝟙 (Hn.obj (TopCat.of ↥B)) := by simp; rfl
    have hcomp_eq : (gMap i j).comp (hΨ j) = hpf i j := by
      ext x a
      simp only [ContinuousMap.comp_apply, gMap, ContinuousMap.coe_mk]
      rw [← hΨ_homeo_apply j x, (hΨ_homeo j).symm_apply_apply]
    have htop_comp : TopCat.ofHom (hpf i j) = TopCat.ofHom (hΨ j) ≫ TopCat.ofHom (gMap i j) := by
      rw [← hcomp_eq]; rfl
    rw [htop_comp, Functor.map_comp, hg_hom, Preadditive.comp_zsmul, Category.comp_id]
  -- Step 4: Apply H3 to get bijectivity of Matrix.mulVec A, hence r2 = r1 and IsUnit A.det
  have hbijA : Function.Bijective (Matrix.mulVec A) :=
    h3 n r1 r2 m S f A hn2 hSf ⟨ψ, hΨ, hpf, hψ0, hΨeq, hΨbij, fun _ _ _ => rfl, hdegA⟩ hcontrK
  have hr_eq : r2 = r1 := eq_of_bijective_mulVec A hbijA
  subst hr_eq
  have hAdet : IsUnit A.det := isUnit_det_of_bijective_mulVec A hbijA
  -- Step 5: Assemble the target existential witness for OMA.R_mo_361723_R1_H4_R1.H1
  refine ⟨n, r2, m, A, S, f, hn2, hAdet, hSf,
    ⟨ψ, hΨ, hpf, hψ0, hΨeq, hΨbij, fun _ _ _ => rfl, hdegA⟩, ?_⟩
  intro P hiso hcol hPK
  exact hiso eF heF (hKF' P hiso hcol hPK)

end OMA.R_mo_361723_R1_H4_R1_H1_R2
