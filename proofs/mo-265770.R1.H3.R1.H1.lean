import OMAReductions.R_mo_265770_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265770_R1_H3_R1_H1

open OMA.S_mo_265770

private def conjProd (S : Set (FreeGroup ℕ)) (L : List (FreeGroup ℕ × S × Bool)) : FreeGroup ℕ :=
  (L.map fun t => t.1 * (if t.2.2 then t.2.1.1 else t.2.1.1⁻¹) * t.1⁻¹).prod

private def formalSum (S : Set (FreeGroup ℕ)) (L : List (FreeGroup ℕ × S × Bool)) :
    FreeAbelianGroup (PresentedGroup S × S) :=
  (L.map fun t => (if t.2.2 then (1 : ℤ) else -1) •
    FreeAbelianGroup.of (PresentedGroup.mk S t.1, t.2.1)).sum

private lemma conjProd_nil (S : Set (FreeGroup ℕ)) : conjProd S [] = 1 := rfl

private lemma conjProd_append (S : Set (FreeGroup ℕ)) (L₁ L₂ : List (FreeGroup ℕ × S × Bool)) :
    conjProd S (L₁ ++ L₂) = conjProd S L₁ * conjProd S L₂ := by
  simp [conjProd]

private lemma formalSum_nil (S : Set (FreeGroup ℕ)) : formalSum S [] = 0 := rfl

private lemma formalSum_append (S : Set (FreeGroup ℕ)) (L₁ L₂ : List (FreeGroup ℕ × S × Bool)) :
    formalSum S (L₁ ++ L₂) = formalSum S L₁ + formalSum S L₂ := by
  simp [formalSum]

private lemma conjProd_mem_normalClosure (S : Set (FreeGroup ℕ))
    (L : List (FreeGroup ℕ × S × Bool)) : conjProd S L ∈ Subgroup.normalClosure S := by
  induction L with
  | nil => exact Subgroup.one_mem _
  | cons t L' ih =>
    simp only [conjProd, List.map_cons, List.prod_cons]
    refine Subgroup.mul_mem _ ?_ ih
    have hs : (if t.2.2 then t.2.1.1 else t.2.1.1⁻¹) ∈ Subgroup.normalClosure S := by
      cases t.2.2
      · exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure t.2.1.2)
      · exact Subgroup.subset_normalClosure t.2.1.2
    exact Subgroup.normalClosure_normal.conj_mem _ hs t.1

private def invList {S : Set (FreeGroup ℕ)} (L : List (FreeGroup ℕ × S × Bool)) :
    List (FreeGroup ℕ × S × Bool) :=
  L.reverse.map fun t => (t.1, t.2.1, !t.2.2)

private lemma conjProd_invList (S : Set (FreeGroup ℕ)) (L : List (FreeGroup ℕ × S × Bool)) :
    conjProd S (invList L) = (conjProd S L)⁻¹ := by
  induction L with
  | nil => simp [invList, conjProd]
  | cons t L' ih =>
    have hinv : invList (t :: L') = invList L' ++ [(t.1, t.2.1, !t.2.2)] := by
      simp [invList]
    rw [hinv, conjProd_append, ih]
    simp only [conjProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
    congr 1
    cases t.2.2 <;> simp [mul_assoc]

private lemma formalSum_invList (S : Set (FreeGroup ℕ)) (L : List (FreeGroup ℕ × S × Bool)) :
    formalSum S (invList L) = -formalSum S L := by
  induction L with
  | nil => simp [invList, formalSum]
  | cons t L' ih =>
    have hinv : invList (t :: L') = invList L' ++ [(t.1, t.2.1, !t.2.2)] := by
      simp [invList]
    rw [hinv, formalSum_append, ih]
    simp only [formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    cases t.2.2 <;> simp [add_comm]

private def conjList {S : Set (FreeGroup ℕ)} (b : FreeGroup ℕ)
    (L : List (FreeGroup ℕ × S × Bool)) : List (FreeGroup ℕ × S × Bool) :=
  L.map fun t => (b * t.1, t.2.1, t.2.2)

private lemma conjProd_conjList (S : Set (FreeGroup ℕ)) (b : FreeGroup ℕ)
    (L : List (FreeGroup ℕ × S × Bool)) :
    conjProd S (conjList b L) = b * conjProd S L * b⁻¹ := by
  induction L with
  | nil => simp [conjList, conjProd]
  | cons t L' ih =>
    simp only [conjList, conjProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    group

private lemma formalSum_conjList (S : Set (FreeGroup ℕ)) {b : FreeGroup ℕ}
    (hb : b ∈ Subgroup.normalClosure S) (L : List (FreeGroup ℕ × S × Bool)) :
    formalSum S (conjList b L) = formalSum S L := by
  have hb1 : PresentedGroup.mk S b = 1 := (PresentedGroup.mk_eq_one_iff).mpr hb
  induction L with
  | nil => simp [conjList, formalSum]
  | cons t L' ih =>
    simp only [conjList, formalSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, map_mul, hb1, one_mul]

private lemma exists_list_of_mem_normalClosure (S : Set (FreeGroup ℕ)) {x : FreeGroup ℕ}
    (hx : x ∈ Subgroup.normalClosure S) : ∃ L, conjProd S L = x := by
  rw [Subgroup.normalClosure] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨s, hs, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
    exact ⟨[(u, ⟨s, hs⟩, true)], by simp [conjProd]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨L₁, rfl⟩ := ihx
    obtain ⟨L₂, rfl⟩ := ihy
    exact ⟨L₁ ++ L₂, conjProd_append S L₁ L₂⟩
  | inv x _ ihx =>
    obtain ⟨L, rfl⟩ := ihx
    exact ⟨invList L, conjProd_invList S L⟩

private lemma exists_zero_sum_of_mem_commutator (S : Set (FreeGroup ℕ))
    {z : ↥(Subgroup.normalClosure S)} (hz : z ∈ commutator ↥(Subgroup.normalClosure S)) :
    ∃ L, conjProd S L = z.1 ∧ formalSum S L = 0 := by
  let K : Subgroup ↥(Subgroup.normalClosure S) :=
    { carrier := {w | ∃ L, conjProd S L = w.1 ∧ formalSum S L = 0}
      one_mem' := ⟨[], rfl, rfl⟩
      mul_mem' := by
        rintro a b ⟨L₁, h1p, h1s⟩ ⟨L₂, h2p, h2s⟩
        exact ⟨L₁ ++ L₂, by rw [conjProd_append, h1p, h2p]; rfl,
          by rw [formalSum_append, h1s, h2s, add_zero]⟩
      inv_mem' := by
        rintro a ⟨L, hp, hs⟩
        exact ⟨invList L, by rw [conjProd_invList, hp]; rfl,
          by rw [formalSum_invList, hs, neg_zero]⟩ }
  have hle : commutator ↥(Subgroup.normalClosure S) ≤ K := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨La, hLa⟩ := exists_list_of_mem_normalClosure S a.2
    refine ⟨La ++ conjList b.1 (invList La), ?_, ?_⟩
    · rw [conjProd_append, conjProd_conjList, conjProd_invList, hLa]
      change a.1 * (b.1 * a.1⁻¹ * b.1⁻¹) = (a * b * a⁻¹ * b⁻¹ : ↥(Subgroup.normalClosure S)).1
      simp [mul_assoc]
    · rw [formalSum_append, formalSum_conjList S b.2, formalSum_invList, add_neg_cancel]
  exact hle hz

private lemma exists_list_of_fag (S : Set (FreeGroup ℕ))
    (x : FreeAbelianGroup (PresentedGroup S × S)) :
    ∃ L : List (FreeGroup ℕ × S × Bool),
      formalSum S L = x ∧
      relationMap S x = Additive.ofMul (Abelianization.of ⟨conjProd S L, conjProd_mem_normalClosure S L⟩) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp only [map_zero, conjProd_nil]
    rfl
  | of p =>
    let u := Classical.choose (PresentedGroup.mk_surjective S p.1)
    have hu : PresentedGroup.mk S u = p.1 := Classical.choose_spec (PresentedGroup.mk_surjective S p.1)
    refine ⟨[(u, p.2, true)], ?_, ?_⟩
    · simp only [formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ↓reduceIte, one_zsmul, hu]
    · simp only [relationMap, FreeAbelianGroup.lift_apply_of]
      congr 2
      apply Subtype.ext
      simp [conjProd, u]
  | neg p ih =>
    obtain ⟨L, hsum, hrel⟩ := ih
    refine ⟨invList L, ?_, ?_⟩
    · rw [formalSum_invList, hsum]
    · rw [map_neg, hrel]
      have heq : (⟨conjProd S (invList L), conjProd_mem_normalClosure S (invList L)⟩ : ↥(Subgroup.normalClosure S)) =
          (⟨conjProd S L, conjProd_mem_normalClosure S L⟩ : ↥(Subgroup.normalClosure S))⁻¹ := by
        apply Subtype.ext
        exact conjProd_invList S L
      rw [heq, map_inv]
      rfl
  | add x y ihx ihy =>
    obtain ⟨L₁, hs₁, hr₁⟩ := ihx
    obtain ⟨L₂, hs₂, hr₂⟩ := ihy
    refine ⟨L₁ ++ L₂, ?_, ?_⟩
    · rw [formalSum_append, hs₁, hs₂]
    · rw [map_add, hr₁, hr₂]
      have heq : (⟨conjProd S (L₁ ++ L₂), conjProd_mem_normalClosure S (L₁ ++ L₂)⟩ : ↥(Subgroup.normalClosure S)) =
          ⟨conjProd S L₁, conjProd_mem_normalClosure S L₁⟩ *
          ⟨conjProd S L₂, conjProd_mem_normalClosure S L₂⟩ := by
        apply Subtype.ext
        exact conjProd_append S L₁ L₂
      rw [heq, map_mul]
      rfl

end OMA.P_mo_265770_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_265770_R1_H3_R1.H1 := by
  intro S hnot
  have hex : ∃ x : FreeAbelianGroup (PresentedGroup S × S), x ≠ 0 ∧ OMA.S_mo_265770.relationMap S x = 0 := by
    by_contra hall
    apply hnot
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    exact hall ⟨x, hx0, hx⟩
  obtain ⟨x, hx0, hrel0⟩ := hex
  obtain ⟨L₀, hsum₀, hrel₀⟩ := OMA.P_mo_265770_R1_H3_R1_H1.exists_list_of_fag S x
  let z : ↥(Subgroup.normalClosure S) :=
    ⟨OMA.P_mo_265770_R1_H3_R1_H1.conjProd S L₀,
     OMA.P_mo_265770_R1_H3_R1_H1.conjProd_mem_normalClosure S L₀⟩
  have hz_ab : Abelianization.of z = 1 := by
    have h1 : Additive.ofMul (Abelianization.of z) = (0 : Additive (Abelianization ↥(Subgroup.normalClosure S))) :=
      hrel₀.symm.trans hrel0
    exact Additive.ofMul.injective h1
  have hz_comm : z ∈ commutator ↥(Subgroup.normalClosure S) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact hz_ab
  obtain ⟨L₁, hprod₁, hsum₁⟩ :=
    OMA.P_mo_265770_R1_H3_R1_H1.exists_zero_sum_of_mem_commutator S (Subgroup.inv_mem _ hz_comm)
  refine ⟨L₀ ++ L₁, ?_, ?_⟩
  · change OMA.P_mo_265770_R1_H3_R1_H1.conjProd S (L₀ ++ L₁) = 1
    rw [OMA.P_mo_265770_R1_H3_R1_H1.conjProd_append, hprod₁]
    exact mul_inv_cancel _
  · change OMA.P_mo_265770_R1_H3_R1_H1.formalSum S (L₀ ++ L₁) ≠ 0
    rw [OMA.P_mo_265770_R1_H3_R1_H1.formalSum_append, hsum₀, hsum₁, add_zero]
    exact hx0
