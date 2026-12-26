-- Credit: @ordinarybob
import OMAReductions.R_opg_m_n_cycle_covers_R2_H2_R1
import Mathlib

/-! Proof of Jaeger's 3-cycle cover (binary 8-flow) theorem (`opg-m-n-cycle-covers.R2.H2.R1.H1`):
every bridgeless finite simple graph is covered by three binary cycles.
We generalize to 2-edge-connected finite loopless multigraphs and induct on `|V|`, using
2-edge-cut contraction + `GL_3(ZMod 2)` normalization for the 2-cut case and the
Tutte–Nash-Williams 3-tree-packing theorem on the doubled multigraph `2M` for the 3-edge-connected case. -/

namespace OMA.P_opg_m_n_cycle_covers_R2_H2_R1_H1

open Finset

/- ### Part 1: Multigraphs, `ZMod 2` cycles/cuts, and forest infrastructure -/

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

open scoped Classical

structure MGraph (V E : Type) where
  u : E → V
  v : E → V
  loopless : ∀ e, u e ≠ v e

section BasicNoFintype

variable {V E : Type} (M : MGraph V E)

def MGraph.inc (e : E) (x : V) : Prop := M.u e = x ∨ M.v e = x

def MGraph.IsEven [Fintype E] (χ : E → ZMod 2) : Prop :=
  ∀ x : V, (∑ e : E, if M.inc e x then χ e else 0) = 0

lemma MGraph.isEven_zero [Fintype E] : M.IsEven 0 := by
  intro x; simp

lemma MGraph.isEven_add [Fintype E] {χ₁ χ₂ : E → ZMod 2} (h1 : M.IsEven χ₁) (h2 : M.IsEven χ₂) :
    M.IsEven (χ₁ + χ₂) := by
  intro x
  have : (∑ e : E, if M.inc e x then (χ₁ + χ₂) e else 0) =
      (∑ e : E, if M.inc e x then χ₁ e else 0) + (∑ e : E, if M.inc e x then χ₂ e else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp
  rw [this, h1 x, h2 x, add_zero]

lemma MGraph.isEven_sum [Fintype E] {ι : Type*} (s : Finset ι) (χ : ι → E → ZMod 2)
    (h : ∀ i ∈ s, M.IsEven (χ i)) :
    M.IsEven (fun e => ∑ i ∈ s, χ i e) := by
  intro x
  have : (∑ e : E, if M.inc e x then ∑ i ∈ s, χ i e else 0) =
      ∑ i ∈ s, ∑ e : E, if M.inc e x then χ i e else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    split_ifs <;> simp
  rw [this]
  exact Finset.sum_eq_zero fun i hi => h i hi x

lemma MGraph.inc_indicator_eq (e : E) (z : V) :
    (if M.inc e z then (1 : ZMod 2) else 0) =
      (if z = M.u e then 1 else 0) + (if z = M.v e then 1 else 0) := by
  have hne := M.loopless e
  unfold MGraph.inc
  by_cases hu : z = M.u e
  · subst hu; simp [hne]
  · by_cases hv : z = M.v e
    · subst hv; simp [hne.symm]
    · simp [hu, hv, Ne.symm hu, Ne.symm hv]

lemma MGraph.isEven_cut_sum [Fintype V] [Fintype E] {χ : E → ZMod 2} (hχ : M.IsEven χ) (φ : V → ZMod 2) :
    (∑ e : E, χ e * (φ (M.u e) + φ (M.v e))) = 0 := by
  have h1 : ∀ e : E, χ e * (φ (M.u e) + φ (M.v e)) =
      ∑ x : V, (if M.inc e x then χ e else 0) * φ x := by
    intro e
    have hne := M.loopless e
    have hs : ∑ x : V, (if M.inc e x then χ e else 0) * φ x =
        ∑ x : V, ((if x = M.u e then χ e * φ x else 0) + (if x = M.v e then χ e * φ x else 0)) := by
      apply Finset.sum_congr rfl; intro x _
      unfold MGraph.inc
      by_cases hu : x = M.u e
      · subst hu; simp [hne]
      · by_cases hv : x = M.v e
        · subst hv; simp [hne.symm]
        · simp [hu, hv, Ne.symm hu, Ne.symm hv]
    rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [mul_add]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro x _
  rw [← Finset.sum_mul, hχ x, zero_mul]

def MGraph.Adj (F : Finset E) (x y : V) : Prop :=
  ∃ e ∈ F, (M.u e = x ∧ M.v e = y) ∨ (M.u e = y ∧ M.v e = x)

def MGraph.Reach (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (M.Adj F)

lemma MGraph.adj_symm {F : Finset E} {x y : V} (h : M.Adj F x y) : M.Adj F y x := by
  obtain ⟨e, he, h1 | h2⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma MGraph.reach_refl (F : Finset E) (x : V) : M.Reach F x x :=
  Relation.ReflTransGen.refl

lemma MGraph.reach_trans {F : Finset E} {x y z : V} (h1 : M.Reach F x y) (h2 : M.Reach F y z) :
    M.Reach F x z :=
  Relation.ReflTransGen.trans h1 h2

lemma MGraph.reach_symm {F : Finset E} {x y : V} (h : M.Reach F x y) : M.Reach F y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (M.adj_symm hab) ih

lemma MGraph.reach_mono {F₁ F₂ : Finset E} (hsub : F₁ ⊆ F₂) {x y : V} (h : M.Reach F₁ x y) :
    M.Reach F₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, hdir⟩ := hab
    exact Relation.ReflTransGen.tail ih ⟨e, hsub he, hdir⟩

lemma MGraph.reach_edge {F : Finset E} {e : E} (he : e ∈ F) : M.Reach F (M.u e) (M.v e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

end BasicNoFintype

section Basic

variable {V E : Type} [Fintype V] [Fintype E]
variable (M : MGraph V E)

omit [Fintype V] in
lemma MGraph.reach_exists_zmod2_path {F : Finset E} {x y : V} (h : M.Reach F x y) :
    ∃ χ : E → ZMod 2, (∀ e, χ e ≠ 0 → e ∈ F) ∧
      ∀ z : V, (∑ e : E, if M.inc e z then χ e else 0) =
        (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
  induction h with
  | refl =>
    refine ⟨0, fun _ h => absurd rfl h, fun z => ?_⟩
    simp [zmod2_add_self]
  | @tail w y _ hwy ih =>
    obtain ⟨χ₁, hsupp₁, hbd₁⟩ := ih
    obtain ⟨e₀, he₀, hdir⟩ := hwy
    let χ : E → ZMod 2 := fun e => χ₁ e + (if e = e₀ then 1 else 0)
    refine ⟨χ, ?_, ?_⟩
    · intro e he
      by_cases hee : e = e₀
      · exact hee ▸ he₀
      · apply hsupp₁
        simpa [χ, hee] using he
    · intro z
      have hsplit : (∑ e : E, if M.inc e z then χ e else 0) =
          (∑ e : E, if M.inc e z then χ₁ e else 0) + (if M.inc e₀ z then 1 else 0) := by
        have hs : (∑ e : E, if M.inc e z then χ e else 0) =
            (∑ e : E, if M.inc e z then χ₁ e else 0) +
            (∑ e : E, if e = e₀ then (if M.inc e z then (1 : ZMod 2) else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _
          dsimp [χ]; split_ifs <;> simp
        rw [hs, Finset.sum_ite_eq']
        simp
      rw [hsplit, hbd₁ z, M.inc_indicator_eq e₀ z]
      rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
        calc (if z = x then (1 : ZMod 2) else 0) + (if z = w then 1 else 0) +
              ((if z = w then 1 else 0) + (if z = y then 1 else 0))
            = (if z = x then (1 : ZMod 2) else 0) +
              ((if z = w then 1 else 0) + (if z = w then 1 else 0)) + (if z = y then 1 else 0) := by ring
          _ = (if z = x then (1 : ZMod 2) else 0) + (if z = y then 1 else 0) := by
              rw [zmod2_add_self, add_zero]
      · rw [hu, hv]
        calc (if z = x then (1 : ZMod 2) else 0) + (if z = w then 1 else 0) +
              ((if z = y then 1 else 0) + (if z = w then 1 else 0))
            = (if z = x then (1 : ZMod 2) else 0) +
              ((if z = w then 1 else 0) + (if z = w then 1 else 0)) + (if z = y then 1 else 0) := by ring
          _ = (if z = x then (1 : ZMod 2) else 0) + (if z = y then 1 else 0) := by
              rw [zmod2_add_self, add_zero]

omit [Fintype V] in
/-- Fundamental binary cycle of `e ∉ S` relative to a subgraph `S` connecting `u e` to `v e`. -/
lemma MGraph.exists_fund_cycle {S : Finset E} {e : E} (he : e ∉ S)
    (hr : M.Reach S (M.u e) (M.v e)) :
    ∃ χ : E → ZMod 2, M.IsEven χ ∧ χ e = 1 ∧ ∀ f, χ f ≠ 0 → f = e ∨ f ∈ S := by
  obtain ⟨χp, hsupp, hbd⟩ := M.reach_exists_zmod2_path hr
  let χ : E → ZMod 2 := fun f => χp f + (if f = e then 1 else 0)
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro z
    have hsplit : (∑ f : E, if M.inc f z then χ f else 0) =
        (∑ f : E, if M.inc f z then χp f else 0) + (if M.inc e z then 1 else 0) := by
      have hs : (∑ f : E, if M.inc f z then χ f else 0) =
          (∑ f : E, if M.inc f z then χp f else 0) +
          (∑ f : E, if f = e then (if M.inc f z then (1 : ZMod 2) else 0) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro f _
        dsimp [χ]; split_ifs <;> simp
      rw [hs, Finset.sum_ite_eq']; simp
    rw [hsplit, hbd z, M.inc_indicator_eq e z, zmod2_add_self]
  · have hpe : χp e = 0 := by
      by_contra hne; exact he (hsupp e hne)
    simp [χ, hpe]
  · intro f hf
    by_cases hfe : f = e
    · exact Or.inl hfe
    · exact Or.inr (hsupp f (by simpa [χ, hfe] using hf))

/-- Connected-component set of `x` in `F`. -/
noncomputable def MGraph.compSet (F : Finset E) (x : V) : Finset V :=
  Finset.univ.filter fun y => M.Reach F x y

noncomputable def MGraph.numComps (F : Finset E) : ℕ :=
  (Finset.univ.image (M.compSet F)).card

omit [Fintype E] in
lemma MGraph.mem_compSet (F : Finset E) (x y : V) : y ∈ M.compSet F x ↔ M.Reach F x y := by
  simp [MGraph.compSet]

omit [Fintype E] in
lemma MGraph.compSet_nonempty (F : Finset E) (x : V) : (M.compSet F x).Nonempty :=
  ⟨x, (M.mem_compSet F x x).mpr (M.reach_refl F x)⟩

omit [Fintype E] in
lemma MGraph.compSet_eq_iff (F : Finset E) (x y : V) :
    M.compSet F x = M.compSet F y ↔ M.Reach F x y := by
  constructor
  · intro h
    have hy : y ∈ M.compSet F y := (M.mem_compSet F y y).mpr (M.reach_refl F y)
    rw [← h, M.mem_compSet] at hy; exact hy
  · intro h
    ext z
    simp only [M.mem_compSet]
    exact ⟨fun hz => M.reach_trans (M.reach_symm h) hz, fun hz => M.reach_trans h hz⟩

omit [Fintype E] in
lemma MGraph.numComps_empty : M.numComps ∅ = Fintype.card V := by
  unfold MGraph.numComps
  rw [Finset.card_image_of_injective, Finset.card_univ]
  intro x y h
  rw [M.compSet_eq_iff] at h
  cases h with
  | refl => rfl
  | tail _ hab => obtain ⟨e, he, _⟩ := hab; simp at he

omit [Fintype E] in
lemma MGraph.numComps_pos [Nonempty V] (F : Finset E) : 0 < M.numComps F := by
  unfold MGraph.numComps
  exact Finset.card_pos.mpr ⟨M.compSet F (Classical.arbitrary V), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

omit [Fintype E] in
lemma MGraph.numComps_le_of_reach_imp {F₁ F₂ : Finset E}
    (h : ∀ x y, M.Reach F₁ x y → M.Reach F₂ x y) : M.numComps F₂ ≤ M.numComps F₁ := by
  let φ : Finset V → Finset V := fun S => if hs : S.Nonempty then M.compSet F₂ hs.choose else ∅
  have hφ : ∀ x : V, φ (M.compSet F₁ x) = M.compSet F₂ x := by
    intro x
    have hne := M.compSet_nonempty F₁ x
    simp only [φ, hne, ↓reduceDIte]
    rw [M.compSet_eq_iff]
    exact M.reach_symm (h _ _ ((M.mem_compSet F₁ x _).mp hne.choose_spec))
  have himg : Finset.univ.image (M.compSet F₂) = (Finset.univ.image (M.compSet F₁)).image φ := by
    rw [Finset.image_image]
    apply Finset.image_congr; intro x _; exact (hφ x).symm
  unfold MGraph.numComps
  rw [himg]
  exact Finset.card_image_le

omit [Fintype E] in
lemma MGraph.reach_iff_of_imp_of_numComps_eq {F₁ F₂ : Finset E}
    (h : ∀ x y, M.Reach F₁ x y → M.Reach F₂ x y) (heq : M.numComps F₂ = M.numComps F₁) :
    ∀ x y, M.Reach F₂ x y ↔ M.Reach F₁ x y := by
  let φ : Finset V → Finset V := fun S => if hs : S.Nonempty then M.compSet F₂ hs.choose else ∅
  have hφ : ∀ x : V, φ (M.compSet F₁ x) = M.compSet F₂ x := by
    intro x
    have hne := M.compSet_nonempty F₁ x
    simp only [φ, hne, ↓reduceDIte]
    rw [M.compSet_eq_iff]
    exact M.reach_symm (h _ _ ((M.mem_compSet F₁ x _).mp hne.choose_spec))
  have himg : Finset.univ.image (M.compSet F₂) = (Finset.univ.image (M.compSet F₁)).image φ := by
    rw [Finset.image_image]
    apply Finset.image_congr; intro x _; exact (hφ x).symm
  have hcard : ((Finset.univ.image (M.compSet F₁)).image φ).card =
      (Finset.univ.image (M.compSet F₁)).card := by
    rw [← himg]; exact heq
  have hinj : Set.InjOn φ (Finset.univ.image (M.compSet F₁) : Set (Finset V)) :=
    Finset.injOn_of_card_image_eq hcard
  intro x y
  refine ⟨fun h2 => ?_, h x y⟩
  have hEq : φ (M.compSet F₁ x) = φ (M.compSet F₁ y) := by
    rw [hφ, hφ, M.compSet_eq_iff]; exact h2
  have h1 := hinj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ y))) hEq
  exact (M.compSet_eq_iff F₁ x y).mp h1

omit [Fintype V] [Fintype E] in
lemma MGraph.reach_insert_iff (F : Finset E) (e : E) (x y : V) :
    M.Reach (insert e F) x y ↔
      M.Reach F x y ∨
      (M.Reach F x (M.u e) ∧ M.Reach F (M.v e) y) ∨
      (M.Reach F x (M.v e) ∧ M.Reach F (M.u e) y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (M.reach_refl F x)
    | @tail a b _ hab ih =>
      obtain ⟨f, hf, hdir⟩ := hab
      rw [Finset.mem_insert] at hf
      rcases hf with rfl | hfF
      · rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨hu ▸ h1, hv ▸ M.reach_refl F _⟩)
          · exact Or.inr (Or.inl ⟨h1, hv ▸ M.reach_refl F _⟩)
          · exact Or.inl (hv ▸ h1)
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨hv ▸ h1, hu ▸ M.reach_refl F _⟩)
          · exact Or.inl (hu ▸ h1)
          · exact Or.inr (Or.inr ⟨h1, hu ▸ M.reach_refl F _⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.ReflTransGen.tail h1 ⟨f, hfF, hdir⟩)
        · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.tail h2 ⟨f, hfF, hdir⟩⟩)
        · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.tail h2 ⟨f, hfF, hdir⟩⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact M.reach_mono (Finset.subset_insert e F) h
    · exact M.reach_trans (M.reach_mono (Finset.subset_insert e F) h1)
        (M.reach_trans (M.reach_edge (Finset.mem_insert_self e F)) (M.reach_mono (Finset.subset_insert e F) h2))
    · exact M.reach_trans (M.reach_mono (Finset.subset_insert e F) h1)
        (M.reach_trans (M.reach_symm (M.reach_edge (Finset.mem_insert_self e F)))
          (M.reach_mono (Finset.subset_insert e F) h2))

omit [Fintype E] in
lemma MGraph.numComps_insert_of_not_reach {F : Finset E} {e : E}
    (h : ¬ M.Reach F (M.u e) (M.v e)) : M.numComps (insert e F) + 1 = M.numComps F := by
  let φ : Finset V → Finset V := fun S =>
    if hs : S.Nonempty then M.compSet (insert e F) hs.choose else ∅
  have hφ : ∀ x : V, φ (M.compSet F x) = M.compSet (insert e F) x := by
    intro x
    have hne := M.compSet_nonempty F x
    simp only [φ, hne, ↓reduceDIte]
    rw [M.compSet_eq_iff]
    exact M.reach_symm (M.reach_mono (Finset.subset_insert e F)
      ((M.mem_compSet F x _).mp hne.choose_spec))
  let B := Finset.univ.image (M.compSet F)
  let B' := B.erase (M.compSet F (M.v e))
  have hv_mem : M.compSet F (M.v e) ∈ B := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hne_uv : M.compSet F (M.u e) ≠ M.compSet F (M.v e) := by
    intro heq; exact h ((M.compSet_eq_iff F _ _).mp heq)
  have himg : Finset.univ.image (M.compSet (insert e F)) = B'.image φ := by
    ext T
    simp only [Finset.mem_image, Finset.mem_univ, true_and, B', B, Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hxv : M.compSet F x = M.compSet F (M.v e)
      · refine ⟨M.compSet F (M.u e), ⟨hne_uv, ⟨M.u e, rfl⟩⟩, ?_⟩
        rw [hφ, M.compSet_eq_iff]
        have hxve : M.Reach F (M.v e) x := M.reach_symm ((M.compSet_eq_iff F x (M.v e)).mp hxv)
        exact M.reach_trans (M.reach_edge (Finset.mem_insert_self e F))
          (M.reach_mono (Finset.subset_insert e F) hxve)
      · exact ⟨M.compSet F x, ⟨hxv, ⟨x, rfl⟩⟩, hφ x⟩
    · rintro ⟨S, ⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨x, (hφ x).symm⟩
  have hinj : Set.InjOn φ (B' : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe] at hS₁ hS₂
    simp only [B', B, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at hS₁ hS₂
    obtain ⟨hne1, x, rfl⟩ := hS₁
    obtain ⟨hne2, y, rfl⟩ := hS₂
    rw [hφ, hφ, M.compSet_eq_iff, M.reach_insert_iff] at heq
    have hnx : ¬ M.Reach F x (M.v e) := fun hr => hne1 ((M.compSet_eq_iff F x (M.v e)).mpr hr)
    have hny : ¬ M.Reach F (M.v e) y := fun hr => hne2 ((M.compSet_eq_iff F y (M.v e)).mpr (M.reach_symm hr))
    rcases heq with hxy | ⟨_, hvy⟩ | ⟨hxv, _⟩
    · exact (M.compSet_eq_iff F x y).mpr hxy
    · exact absurd hvy hny
    · exact absurd hxv hnx
  have hcard1 : M.numComps (insert e F) = B'.card := by
    unfold MGraph.numComps
    rw [himg, Finset.card_image_of_injOn hinj]
  have hcard2 : B'.card + 1 = B.card := Finset.card_erase_add_one hv_mem
  have hB : M.numComps F = B.card := rfl
  omega

def MGraph.IsForest (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ M.Reach (F.erase e) (M.u e) (M.v e)

omit [Fintype V] [Fintype E] in
lemma MGraph.isForest_empty : M.IsForest ∅ := by
  intro e he; simp at he

omit [Fintype V] [Fintype E] in
lemma MGraph.isForest_subset {F₁ F₂ : Finset E} (hsub : F₁ ⊆ F₂) (h2 : M.IsForest F₂) :
    M.IsForest F₁ := by
  intro e he hr
  exact h2 e (hsub he) (M.reach_mono (Finset.erase_subset_erase e hsub) hr)

omit [Fintype V] [Fintype E] in
lemma MGraph.isForest_insert {F : Finset E} {e : E} (hF : M.IsForest F) (he : e ∉ F)
    (hnr : ¬ M.Reach F (M.u e) (M.v e)) : M.IsForest (insert e F) := by
  intro f hf hr
  rw [Finset.mem_insert] at hf
  rcases hf with rfl | hfF
  · rw [Finset.erase_insert he] at hr; exact hnr hr
  · have hfe : f ≠ e := fun h => he (h ▸ hfF)
    have her : (insert e F).erase f = insert e (F.erase f) := Finset.erase_insert_of_ne hfe.symm
    rw [her, M.reach_insert_iff] at hr
    rcases hr with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hF f hfF h1
    · exact hnr (M.reach_trans (M.reach_symm (M.reach_mono (Finset.erase_subset f F) h1))
        (M.reach_trans (M.reach_edge hfF) (M.reach_symm (M.reach_mono (Finset.erase_subset f F) h2))))
    · exact hnr (M.reach_trans (M.reach_mono (Finset.erase_subset f F) h2)
        (M.reach_trans (M.reach_symm (M.reach_edge hfF)) (M.reach_mono (Finset.erase_subset f F) h1)))

omit [Fintype E] in
lemma MGraph.forest_card_add_numComps {F : Finset E} (hF : M.IsForest F) :
    F.card + M.numComps F = Fintype.card V := by
  induction F using Finset.induction with
  | empty => simp [M.numComps_empty]
  | @insert e F he ih =>
    have hF' : M.IsForest F := M.isForest_subset (Finset.subset_insert e F) hF
    have hnr : ¬ M.Reach F (M.u e) (M.v e) := by
      have h := hF e (Finset.mem_insert_self e F)
      rwa [Finset.erase_insert he] at h
    have hnc := M.numComps_insert_of_not_reach hnr
    rw [Finset.card_insert_of_notMem he]
    have hih := ih hF'
    omega

omit [Fintype V] in
lemma MGraph.isForest_of_no_even {F : Finset E}
    (h : ∀ χ : E → ZMod 2, M.IsEven χ → (∀ e, χ e ≠ 0 → e ∈ F) → χ = 0) :
    M.IsForest F := by
  intro e he hr
  obtain ⟨χ, heven, hxe, hsupp⟩ := M.exists_fund_cycle (Finset.notMem_erase e F) hr
  have hsuppF : ∀ f, χ f ≠ 0 → f ∈ F := by
    intro f hf
    rcases hsupp f hf with rfl | hf'
    · exact he
    · exact Finset.mem_of_mem_erase hf'
  have hzero := h χ heven hsuppF
  rw [hzero] at hxe
  exact absurd hxe zero_ne_one

lemma MGraph.not_exists_even_of_isForest {F : Finset E} (hF : M.IsForest F)
    {χ : E → ZMod 2} (hχ : M.IsEven χ) (hsupp : ∀ e, χ e ≠ 0 → e ∈ F) : χ = 0 := by
  by_contra hne
  have hex : ∃ e : E, χ e ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨e, he⟩ := hex
  have heF : e ∈ F := hsupp e he
  let φ : V → ZMod 2 := fun x => if M.Reach (F.erase e) (M.u e) x then 1 else 0
  have hsum := M.isEven_cut_sum hχ φ
  have hsingle : (∑ f : E, χ f * (φ (M.u f) + φ (M.v f))) = 1 := by
    rw [Finset.sum_eq_single e]
    · have h1 : φ (M.u e) = 1 := by simp [φ, M.reach_refl]
      have h2 : φ (M.v e) = 0 := by simp [φ, hF e heF]
      rw [h1, h2, zmod2_eq_one_of_ne_zero he]; simp
    · intro f _ hfe
      by_cases hf0 : χ f = 0
      · simp [hf0]
      · have hf' : f ∈ F.erase e := Finset.mem_erase.mpr ⟨hfe, hsupp f hf0⟩
        have hφeq : φ (M.u f) = φ (M.v f) := by
          have hiff : M.Reach (F.erase e) (M.u e) (M.u f) ↔ M.Reach (F.erase e) (M.u e) (M.v f) :=
            ⟨fun h => M.reach_trans h (M.reach_edge hf'),
             fun h => M.reach_trans h (M.reach_symm (M.reach_edge hf'))⟩
          simp [φ, hiff]
        rw [hφeq, zmod2_add_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hsingle] at hsum
  exact absurd hsum one_ne_zero

/-- Simultaneous exchange lemma for forests along a chordless augmenting path. -/
lemma MGraph.forest_exchange {F : Finset E} (hF : M.IsForest F)
    (idx : Finset ℕ) (ein eout : ℕ → E)
    (hin_notF : ∀ r ∈ idx, ein r ∉ F)
    (hout_inF : ∀ r ∈ idx, eout r ∈ F)
    (hin_inj : Set.InjOn ein (idx : Set ℕ))
    (hout_inj : Set.InjOn eout (idx : Set ℕ))
    (hreach : ∀ r ∈ idx, M.Reach F (M.u (ein r)) (M.v (ein r)))
    (hcut : ∀ r ∈ idx, ¬ M.Reach (F.erase (eout r)) (M.u (ein r)) (M.v (ein r)))
    (hno_fwd : ∀ a ∈ idx, ∀ b ∈ idx, a < b → M.Reach (F.erase (eout b)) (M.u (ein a)) (M.v (ein a))) :
    let F' := (F \ idx.image eout) ∪ idx.image ein
    M.IsForest F' ∧ F'.card = F.card ∧ ∀ x y, M.Reach F' x y ↔ M.Reach F x y := by
  intro F'
  have hsub_out : idx.image eout ⊆ F := by
    intro e he; rw [Finset.mem_image] at he; obtain ⟨r, hr, rfl⟩ := he; exact hout_inF r hr
  have hdisj_in : Disjoint (F \ idx.image eout) (idx.image ein) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_image] at he2; obtain ⟨r, hr, rfl⟩ := he2
    exact hin_notF r hr (Finset.mem_sdiff.mp he1).1
  have hcard : F'.card = F.card := by
    dsimp [F']
    rw [Finset.card_union_of_disjoint hdisj_in, Finset.card_sdiff_of_subset hsub_out,
      Finset.card_image_of_injOn hout_inj, Finset.card_image_of_injOn hin_inj]
    have hle : idx.card ≤ F.card := by
      calc idx.card = (idx.image eout).card := (Finset.card_image_of_injOn hout_inj).symm
        _ ≤ F.card := Finset.card_le_card hsub_out
    omega
  have hF'_forest : M.IsForest F' := by
    apply M.isForest_of_no_even
    intro χ hχ hsupp
    by_contra hne
    have hhit : ∃ r ∈ idx, χ (ein r) ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hsuppF : ∀ e, χ e ≠ 0 → e ∈ F := by
        intro e he
        have he' := hsupp e he
        dsimp [F'] at he'
        rw [Finset.mem_union] at he'
        rcases he' with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).1
        · rw [Finset.mem_image] at h2; obtain ⟨r, hr, rfl⟩ := h2
          exact absurd (hnone r hr) he
      exact hne (M.not_exists_even_of_isForest hF hχ hsuppF)
    let hitSet := idx.filter fun r => χ (ein r) ≠ 0
    have hhit_ne : hitSet.Nonempty := by
      obtain ⟨r, hr, hxr⟩ := hhit; exact ⟨r, Finset.mem_filter.mpr ⟨hr, hxr⟩⟩
    let b := hitSet.max' hhit_ne
    have hb_mem : b ∈ hitSet := Finset.max'_mem hitSet hhit_ne
    have hb_idx : b ∈ idx := (Finset.mem_filter.mp hb_mem).1
    have hb_nz : χ (ein b) ≠ 0 := (Finset.mem_filter.mp hb_mem).2
    let φ : V → ZMod 2 := fun x => if M.Reach (F.erase (eout b)) (M.u (eout b)) x then 1 else 0
    have hsum := M.isEven_cut_sum hχ φ
    -- Check that for ein b, φ(u) ≠ φ(v) since Reach F (u,v) and ¬ Reach (F.erase (eout b)) (u,v)
    have hb_cross : φ (M.u (ein b)) + φ (M.v (ein b)) = 1 := by
      have hrf := hreach b hb_idx
      have hfe := hout_inF b hb_idx
      rw [← Finset.insert_erase hfe, M.reach_insert_iff] at hrf
      have hnr := hcut b hb_idx
      have hnuv : ¬ M.Reach (F.erase (eout b)) (M.u (eout b)) (M.v (eout b)) := hF (eout b) hfe
      rcases hrf with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 hnr
      · have hφu : φ (M.u (ein b)) = 1 := by simp [φ, M.reach_symm h1]
        have hφv : φ (M.v (ein b)) = 0 := by
          simp only [φ, ite_eq_right_iff]; intro hbad
          exact (hnuv (M.reach_trans hbad (M.reach_symm h2))).elim
        rw [hφu, hφv]; simp
      · have hφv : φ (M.v (ein b)) = 1 := by simp [φ, h2]
        have hφu : φ (M.u (ein b)) = 0 := by
          simp only [φ, ite_eq_right_iff]; intro hbad
          exact (hnuv (M.reach_trans hbad h1)).elim
        rw [hφu, hφv]; simp
    have hsingle : (∑ e : E, χ e * (φ (M.u e) + φ (M.v e))) = 1 := by
      rw [Finset.sum_eq_single (ein b)]
      · rw [hb_cross, zmod2_eq_one_of_ne_zero hb_nz]; simp
      · intro e _ heb
        by_cases he0 : χ e = 0
        · simp [he0]
        · have heF' := hsupp e he0
          dsimp [F'] at heF'
          rw [Finset.mem_union] at heF'
          have hφeq : φ (M.u e) = φ (M.v e) := by
            rcases heF' with h1 | h2
            · have heF : e ∈ F := (Finset.mem_sdiff.mp h1).1
              have hene : e ≠ eout b := fun h =>
                (Finset.mem_sdiff.mp h1).2 (h ▸ Finset.mem_image_of_mem eout hb_idx)
              have her : e ∈ F.erase (eout b) := Finset.mem_erase.mpr ⟨hene, heF⟩
              have hiff : M.Reach (F.erase (eout b)) (M.u (eout b)) (M.u e) ↔
                  M.Reach (F.erase (eout b)) (M.u (eout b)) (M.v e) :=
                ⟨fun h => M.reach_trans h (M.reach_edge her),
                 fun h => M.reach_trans h (M.reach_symm (M.reach_edge her))⟩
              simp [φ, hiff]
            · rw [Finset.mem_image] at h2
              obtain ⟨a, ha_idx, rfl⟩ := h2
              have ha_hit : a ∈ hitSet := Finset.mem_filter.mpr ⟨ha_idx, he0⟩
              have ha_le : a ≤ b := Finset.le_max' hitSet a ha_hit
              have ha_ne : a ≠ b := fun h => heb (congrArg ein h)
              have ha_lt : a < b := lt_of_le_of_ne ha_le ha_ne
              have hreach_a := hno_fwd a ha_idx b hb_idx ha_lt
              have hiff : M.Reach (F.erase (eout b)) (M.u (eout b)) (M.u (ein a)) ↔
                  M.Reach (F.erase (eout b)) (M.u (eout b)) (M.v (ein a)) :=
                ⟨fun h => M.reach_trans h hreach_a,
                 fun h => M.reach_trans h (M.reach_symm hreach_a)⟩
              simp [φ, hiff]
          rw [hφeq, zmod2_add_self, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle] at hsum
    exact absurd hsum one_ne_zero
  have hreach_imp : ∀ x y, M.Reach F' x y → M.Reach F x y := by
    intro x y h
    induction h with
    | refl => exact M.reach_refl F x
    | @tail a c _ hac ih =>
      obtain ⟨e, heF', hdir⟩ := hac
      have he_reach : M.Reach F (M.u e) (M.v e) := by
        dsimp [F'] at heF'
        rw [Finset.mem_union] at heF'
        rcases heF' with h1 | h2
        · exact M.reach_edge (Finset.mem_sdiff.mp h1).1
        · rw [Finset.mem_image] at h2; obtain ⟨r, hr, rfl⟩ := h2; exact hreach r hr
      rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact M.reach_trans ih (hu ▸ hv ▸ he_reach)
      · exact M.reach_trans ih (hu ▸ hv ▸ M.reach_symm he_reach)
  have hnc_eq : M.numComps F = M.numComps F' := by
    have h1 := M.forest_card_add_numComps hF
    have h2 := M.forest_card_add_numComps hF'_forest
    omega
  exact ⟨hF'_forest, hcard, fun x y => (M.reach_iff_of_imp_of_numComps_eq hreach_imp hnc_eq x y).symm⟩

/- ### Part 2: Tutte–Nash-Williams `k`-tree-packing theorem -/

/-- Auxiliary augmenting digraph for `k` pairwise-disjoint forests `F`. -/
def MGraph.DAdj {k : ℕ} (F : Fin k → Finset E) (y x : E) : Prop :=
  ∃ j : Fin k, x ∈ F j ∧ y ∉ F j ∧
    M.Reach (F j) (M.u y) (M.v y) ∧ ¬ M.Reach ((F j).erase x) (M.u y) (M.v y)

def IsSrc {k : ℕ} (F : Fin k → Finset E) (e : E) : Prop :=
  ∀ j : Fin k, e ∉ F j

def MGraph.IsSnk {k : ℕ} (F : Fin k → Finset E) (e : E) : Prop :=
  ∃ j : Fin k, e ∉ F j ∧ ¬ M.Reach (F j) (M.u e) (M.v e)

def MGraph.IsAugPath {k : ℕ} (F : Fin k → Finset E) (p : List E) : Prop :=
  ∃ hp : p ≠ [], IsSrc F (p.head hp) ∧ M.IsSnk F (p.getLast hp) ∧
    ∀ i (hi : i + 1 < p.length), M.DAdj F p[i] p[i + 1]

omit [Fintype V] [Fintype E] in
lemma MGraph.exists_augPath_of_reflTransGen {k : ℕ} {F : Fin k → Finset E} {a b : E}
    (hsrc : IsSrc F a) (hsnk : M.IsSnk F b)
    (h : Relation.ReflTransGen (M.DAdj F) a b) :
    ∃ p : List E, M.IsAugPath F p := by
  have hgen : ∀ x y, Relation.ReflTransGen (M.DAdj F) x y →
      ∃ p : List E, ∃ hp : p ≠ [], p.head hp = x ∧ p.getLast hp = y ∧
        ∀ i (hi : i + 1 < p.length), M.DAdj F p[i] p[i + 1] := by
    intro x y hxy
    induction hxy with
    | refl =>
      refine ⟨[x], List.cons_ne_nil _ _, rfl, rfl, fun i hi => by simp at hi⟩
    | @tail w z _ hwz ih =>
      obtain ⟨p, hp, hhead, hlast, hstep⟩ := ih
      refine ⟨p ++ [z], List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hp]; exact hhead
      · simp
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i + 1 < p.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
          exact hstep i hil
        · have hi_eq : i = p.length - 1 := by omega
          have h1 : (p ++ [z])[i]'(by simp; omega) = p.getLast hp := by
            rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
            congr 1
          have h2 : (p ++ [z])[i + 1]'(by simp; omega) = z := by
            rw [List.getElem_append_right (by omega)]
            simp [show i + 1 - p.length = 0 by omega]
          rw [h1, h2, hlast]
          exact hwz
  obtain ⟨p, hp, hhead, hlast, hstep⟩ := hgen a b h
  exact ⟨p, hp, hhead ▸ hsrc, hlast ▸ hsnk, hstep⟩

lemma MGraph.augPath_contradicts_max {k : ℕ} {F : Fin k → Finset E}
    (hfor : ∀ j, M.IsForest (F j))
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hmax : ∀ G : Fin k → Finset E, (∀ j, M.IsForest (G j)) →
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) →
      (∑ j : Fin k, (G j).card) ≤ ∑ j : Fin k, (F j).card)
    (hex : ∃ p : List E, M.IsAugPath F p) : False := by
  have hex_len : ∃ n : ℕ, ∃ p : List E, p.length = n ∧ M.IsAugPath F p := by
    obtain ⟨p, hp⟩ := hex; exact ⟨p.length, p, rfl, hp⟩
  let n0 := Nat.find hex_len
  obtain ⟨p, hp_len, hp_ne, hsrc, hsnk, hstep⟩ := Nat.find_spec hex_len
  have hmin : ∀ q : List E, M.IsAugPath F q → p.length ≤ q.length := by
    intro q hq; rw [hp_len]; exact Nat.find_min' hex_len ⟨q, rfl, hq⟩
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
  let m := p.length - 1
  have hm_lt : m < p.length := by omega
  have hp_nodup : p.Nodup := by
    have hno_rep : ∀ i j (hi : i < p.length) (hj : j < p.length), i < j → p[i] = p[j] → False := by
      intro i j hi hj hij heq
      let q := p.take i ++ p.drop j
      have hq_len : q.length = i + (p.length - j) := by simp [q]; omega
      have hq_ne : q ≠ [] := by intro h; rw [h] at hq_len; simp at hq_len; omega
      have hq_valid : M.IsAugPath F q := by
        refine ⟨hq_ne, ?_, ?_, ?_⟩
        · by_cases hi0 : i = 0
          · subst hi0
            have hq0 : q = p.drop j := by simp [q]
            have hhead_q : q.head hq_ne = p[j] := by
              simp only [hq0, List.head_drop]
            rw [hhead_q, ← heq]
            simpa [List.head_eq_getElem] using hsrc
          · have hne_t : p.take i ≠ [] := by
              intro h; have hl := congrArg List.length h; rw [List.length_take, List.length_nil] at hl; omega
            rw [show q.head hq_ne = (p.take i).head hne_t from List.head_append_of_ne_nil hne_t]
            have : (p.take i).head hne_t = p.head hp_ne := by
              rw [List.head_eq_getElem, List.head_eq_getElem, List.getElem_take]
            rw [this]; exact hsrc
        · have hne_d : p.drop j ≠ [] := by
            intro h; have hl := congrArg List.length h; simp at hl; omega
          rw [show q.getLast hq_ne = (p.drop j).getLast hne_d from List.getLast_append_of_ne_nil _ hne_d]
          rw [List.getLast_drop hne_d]; exact hsnk
        · intro t ht
          rw [hq_len] at ht
          by_cases hti : t + 1 < i
          · have h1 : q[t]'(by omega) = p[t] := by
              dsimp [q]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            have h2 : q[t + 1]'(by omega) = p[t + 1] := by
              dsimp [q]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            rw [h1, h2]; exact hstep t (by omega)
          · by_cases hti2 : t + 1 = i
            · have h1 : q[t]'(by omega) = p[t] := by
                dsimp [q]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              have h2 : q[t + 1]'(by omega) = p[j] := by
                dsimp [q]; rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                congr 1; simp; omega
              have hpj : p[j] = p[t + 1]'(by omega) := by rw [← heq]; congr 1; omega
              rw [h1, h2, hpj]; exact hstep t (by omega)
            · have h1 : q[t]'(by omega) = p[j + (t - i)] := by
                dsimp [q]; rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                congr 1; simp; omega
              have h2 : q[t + 1]'(by omega) = p[j + (t - i) + 1] := by
                dsimp [q]; rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                congr 1; simp; omega
              rw [h1, h2]; exact hstep (j + (t - i)) (by omega)
      have hle := hmin q hq_valid
      omega
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    by_contra hne
    have hij_ne : i ≠ j := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact hno_rep i j hi hj hij heq
    · exact hno_rep j i hj hi hji heq.symm
  have hno_mid_src : ∀ i (hi : 0 < i) (hlt : i < p.length), ¬ IsSrc F p[i] := by
    intro i hi hlt hsi
    let q := p.drop i
    have hq_len : q.length = p.length - i := by simp [q]
    have hq_ne : q ≠ [] := by intro h; rw [h] at hq_len; simp at hq_len; omega
    have hq_valid : M.IsAugPath F q := by
      refine ⟨hq_ne, ?_, ?_, ?_⟩
      · rw [List.head_eq_getElem]; simpa [q] using hsi
      · rw [List.getLast_drop hq_ne]; exact hsnk
      · intro t ht
        dsimp [q] at ht ⊢; rw [List.getElem_drop, List.getElem_drop]
        simpa [Nat.add_assoc] using hstep (i + t) (by simp at ht; omega)
    have hle := hmin q hq_valid
    omega
  have hno_mid_snk : ∀ i (hi : i + 1 < p.length), ¬ M.IsSnk F p[i] := by
    intro i hi hsi
    let q := p.take (i + 1)
    have hq_len : q.length = i + 1 := by simp [q]; omega
    have hq_ne : q ≠ [] := by intro h; rw [h] at hq_len; simp at hq_len
    have hq_valid : M.IsAugPath F q := by
      refine ⟨hq_ne, ?_, ?_, ?_⟩
      · rw [List.head_eq_getElem]; simpa [q, List.head_eq_getElem] using hsrc
      · rw [List.getLast_eq_getElem]; simpa [q, hq_len] using hsi
      · intro t ht
        dsimp [q]; rw [List.getElem_take, List.getElem_take]
        exact hstep t (by omega)
    have hle := hmin q hq_valid
    omega
  have hno_chord : ∀ a b (hab : a + 1 < b) (hb : b < p.length), ¬ M.DAdj F p[a] p[b] := by
    intro a b hab hb hadj
    let q := p.take (a + 1) ++ p.drop b
    have hq_len : q.length = a + 1 + (p.length - b) := by simp [q]; omega
    have hq_ne : q ≠ [] := by intro h; rw [h] at hq_len; simp at hq_len; omega
    have hq_valid : M.IsAugPath F q := by
      refine ⟨hq_ne, ?_, ?_, ?_⟩
      · have hne_t : p.take (a + 1) ≠ [] := by
          intro h; have hl := congrArg List.length h; rw [List.length_take, List.length_nil] at hl; omega
        rw [show q.head hq_ne = (p.take (a + 1)).head hne_t from List.head_append_of_ne_nil hne_t]
        rw [List.head_eq_getElem, List.getElem_take]
        simpa [List.head_eq_getElem] using hsrc
      · have hne_d : p.drop b ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        rw [show q.getLast hq_ne = (p.drop b).getLast hne_d from List.getLast_append_of_ne_nil _ hne_d]
        rw [List.getLast_drop hne_d]; exact hsnk
      · intro t ht
        rw [hq_len] at ht
        by_cases hta : t < a
        · have h1 : q[t]'(by omega) = p[t] := by
            dsimp [q]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          have h2 : q[t + 1]'(by omega) = p[t + 1] := by
            dsimp [q]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          rw [h1, h2]; exact hstep t (by omega)
        · by_cases hta2 : t = a
          · subst hta2
            have h1 : q[t]'(by omega) = p[t] := by
              dsimp [q]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            have h2 : q[t + 1]'(by omega) = p[b] := by
              dsimp [q]; rw [List.getElem_append_right (by simp), List.getElem_drop]
              congr 1; simp; omega
            rw [h1, h2]; exact hadj
          · have h1 : q[t]'(by omega) = p[b + (t - (a + 1))] := by
              dsimp [q]; rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
              congr 1; simp; omega
            have h2 : q[t + 1]'(by omega) = p[b + (t - (a + 1)) + 1] := by
              dsimp [q]; rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
              congr 1; simp; omega
            rw [h1, h2]; exact hstep (b + (t - (a + 1))) (by omega)
    have hle := hmin q hq_valid
    omega
  -- Extract j_* for the sink p[m]
  have hpm_snk : M.IsSnk F p[m] := by simpa [m, List.getLast_eq_getElem] using hsnk
  obtain ⟨j_star, hpm_not_jstar, hpm_nr⟩ := hpm_snk
  -- Helper accessor with dummy default p[0]
  let pe : ℕ → E := fun r => if hr : r < p.length then p[r] else p[0]
  have hpe_eq : ∀ r (hr : r < p.length), pe r = p[r] := fun r hr => by simp [pe, hr]
  have hpe_inj : ∀ r₁ r₂, r₁ < p.length → r₂ < p.length → pe r₁ = pe r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    rw [hpe_eq r₁ h1, hpe_eq r₂ h2] at heq
    have := (List.nodup_iff_injective_getElem.mp hp_nodup) (a₁ := ⟨r₁, h1⟩) (a₂ := ⟨r₂, h2⟩) heq
    exact congrArg Fin.val this
  let idxJ : Fin k → Finset ℕ := fun j => (Finset.range m).filter fun r => pe (r + 1) ∈ F j
  let Fmid : Fin k → Finset E := fun j =>
    (F j \ (idxJ j).image (fun r => pe (r + 1))) ∪ (idxJ j).image pe
  let F' : Fin k → Finset E := fun j => if j = j_star then insert (pe m) (Fmid j) else Fmid j
  have hmid_spec : ∀ j : Fin k,
      M.IsForest (Fmid j) ∧ (Fmid j).card = (F j).card ∧
      ∀ x y, M.Reach (Fmid j) x y ↔ M.Reach (F j) x y := by
    intro j
    apply M.forest_exchange (hfor j) (idxJ j) pe (fun r => pe (r + 1))
    · intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hrm : r < m := Finset.mem_range.mp hr'.1
      obtain ⟨j', hj'1, hj'2, _, _⟩ := hstep r (by omega)
      rw [hpe_eq (r + 1) (by omega)] at hr'
      have hjj : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj j' j hne) hj'1 hr'.2
      subst hjj
      rwa [hpe_eq r (by omega)]
    · intro r hr; exact (Finset.mem_filter.mp hr).2
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
      have h2 : r₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
      exact hpe_inj r₁ r₂ (by omega) (by omega) heq
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
      have h2 : r₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
      have := hpe_inj (r₁ + 1) (r₂ + 1) (by omega) (by omega) heq
      omega
    · intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hrm : r < m := Finset.mem_range.mp hr'.1
      obtain ⟨j', hj'1, _, hrr, _⟩ := hstep r (by omega)
      rw [hpe_eq (r + 1) (by omega)] at hr'
      have hjj : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj j' j hne) hj'1 hr'.2
      subst hjj
      rwa [hpe_eq r (by omega)]
    · intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hrm : r < m := Finset.mem_range.mp hr'.1
      obtain ⟨j', hj'1, _, _, hrc⟩ := hstep r (by omega)
      rw [hpe_eq (r + 1) (by omega)] at hr'
      have hjj : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj j' j hne) hj'1 hr'.2
      subst hjj
      rwa [hpe_eq r (by omega), hpe_eq (r + 1) (by omega)]
    · intro a ha b hb hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have ham : a < m := Finset.mem_range.mp ha'.1
      have hbm : b < m := Finset.mem_range.mp hb'.1
      have hnc := hno_chord a (b + 1) (by omega) (by omega)
      rw [hpe_eq a (by omega), hpe_eq (b + 1) (by omega)]
      have ha_not_snk := hno_mid_snk a (by omega)
      -- Since p[a] ∉ Snk, either p[a] ∈ F j or Reach (F j) (u p[a]) (v p[a]).
      by_cases haF : p[a] ∈ F j
      · -- Can p[a] = p[b+1]? No, a < b+1 and Nodup!
        have hane : p[a] ≠ p[b + 1] := fun h => by
          have := hpe_inj a (b + 1) (by omega) (by omega) (by rw [hpe_eq, hpe_eq]; exact h)
          omega
        exact M.reach_edge (Finset.mem_erase.mpr ⟨hane, haF⟩)
      · have hareach : M.Reach (F j) (M.u p[a]) (M.v p[a]) := by
          by_contra hnr
          exact ha_not_snk ⟨j, haF, hnr⟩
        by_contra hnr_er
        have hpb_in : p[b + 1] ∈ F j := by rw [← hpe_eq (b + 1) (by omega)]; exact hb'.2
        exact hnc ⟨j, hpb_in, haF, hareach, hnr_er⟩
  have hpm_not_Fmid : pe m ∉ Fmid j_star := by
    intro hmem
    dsimp [Fmid] at hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · exact hpm_not_jstar (by rw [← hpe_eq m hm_lt]; exact (Finset.mem_sdiff.mp h1).1)
    · rw [Finset.mem_image] at h2
      obtain ⟨r, hr, hreq⟩ := h2
      have hrm : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have := hpe_inj r m (by omega) hm_lt hreq
      omega
  have hF'_for : ∀ j : Fin k, M.IsForest (F' j) := by
    intro j
    dsimp [F']
    split_ifs with hj
    · subst hj
      obtain ⟨hf, _, hreq⟩ := hmid_spec j
      apply M.isForest_insert hf hpm_not_Fmid
      rw [hreq, hpe_eq m hm_lt]
      exact hpm_nr
    · exact (hmid_spec j).1
  have hF'_disj : ∀ i j : Fin k, i ≠ j → Disjoint (F' i) (F' j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    -- Analyze whether e = pe r for some r < p.length
    by_cases hexr : ∃ r < p.length, pe r = e
    · obtain ⟨r, hr_lt, rfl⟩ := hexr
      have hnot_sdiff : ∀ l : Fin k, pe r ∉ F l \ (idxJ l).image (fun t => pe (t + 1)) := by
        intro l hmem
        have h1 := (Finset.mem_sdiff.mp hmem).1
        have h2 := (Finset.mem_sdiff.mp hmem).2
        by_cases hr0 : r = 0
        · subst hr0
          rw [hpe_eq 0 hp_pos] at h1
          exact hsrc l (by simpa [List.head_eq_getElem] using h1)
        · apply h2
          refine Finset.mem_image.mpr ⟨r - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
          · rwa [show r - 1 + 1 = r by omega]
          · congr 1; omega
      have hmem_F' : ∀ l : Fin k, pe r ∈ F' l →
          (r = m ∧ l = j_star) ∨ (r < m ∧ pe (r + 1) ∈ F l) := by
        intro l hl
        dsimp [F'] at hl
        by_cases hlj : l = j_star
        · rw [if_pos hlj, Finset.mem_insert] at hl
          rcases hl with heq | hmid
          · exact Or.inl ⟨hpe_inj r m hr_lt hm_lt heq, hlj⟩
          · dsimp [Fmid] at hmid
            rw [Finset.mem_union] at hmid
            rcases hmid with hs | ha
            · exact absurd hs (hnot_sdiff l)
            · rw [Finset.mem_image] at ha
              obtain ⟨t, ht, hteq⟩ := ha
              have ht' := Finset.mem_filter.mp ht
              have htm : t < m := Finset.mem_range.mp ht'.1
              have htr : t = r := hpe_inj t r (by omega) hr_lt hteq
              subst htr; exact Or.inr ⟨htm, ht'.2⟩
        · rw [if_neg hlj] at hl
          dsimp [Fmid] at hl
          rw [Finset.mem_union] at hl
          rcases hl with hs | ha
          · exact absurd hs (hnot_sdiff l)
          · rw [Finset.mem_image] at ha
            obtain ⟨t, ht, hteq⟩ := ha
            have ht' := Finset.mem_filter.mp ht
            have htm : t < m := Finset.mem_range.mp ht'.1
            have htr : t = r := hpe_inj t r (by omega) hr_lt hteq
            subst htr; exact Or.inr ⟨htm, ht'.2⟩
      rcases hmem_F' i hei with ⟨rfl, rfl⟩ | ⟨hrm, hi1⟩
      · rcases hmem_F' j hej with ⟨_, rfl⟩ | ⟨hrm, _⟩
        · exact hij rfl
        · omega
      · rcases hmem_F' j hej with ⟨rfl, _⟩ | ⟨_, hj1⟩
        · omega
        · exact Finset.disjoint_left.mp (hdisj i j hij) hi1 hj1
    · push Not at hexr
      have hmem_F : ∀ l : Fin k, e ∈ F' l → e ∈ F l := by
        intro l hl
        dsimp [F'] at hl
        by_cases hlj : l = j_star
        · rw [if_pos hlj, Finset.mem_insert] at hl
          rcases hl with rfl | hmid
          · exact absurd rfl (hexr m hm_lt)
          · dsimp [Fmid] at hmid; rw [Finset.mem_union] at hmid
            rcases hmid with hs | ha
            · exact (Finset.mem_sdiff.mp hs).1
            · rw [Finset.mem_image] at ha; obtain ⟨t, ht, rfl⟩ := ha
              have htm : t < m := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
              exact absurd rfl (hexr t (by omega))
        · rw [if_neg hlj] at hl
          dsimp [Fmid] at hl; rw [Finset.mem_union] at hl
          rcases hl with hs | ha
          · exact (Finset.mem_sdiff.mp hs).1
          · rw [Finset.mem_image] at ha; obtain ⟨t, ht, rfl⟩ := ha
            have htm : t < m := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
            exact absurd rfl (hexr t (by omega))
      exact Finset.disjoint_left.mp (hdisj i j hij) (hmem_F i hei) (hmem_F j hej)
  have hsum_gt : (∑ j : Fin k, (F j).card) < ∑ j : Fin k, (F' j).card := by
    have hcard_F' : ∀ j : Fin k, (F' j).card = (F j).card + if j = j_star then 1 else 0 := by
      intro j
      dsimp [F']
      split_ifs with hj
      · subst hj; rw [Finset.card_insert_of_notMem hpm_not_Fmid, (hmid_spec j).2.1]
      · rw [(hmid_spec j).2.1, add_zero]
    simp_rw [hcard_F']
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hle := hmax F' hF'_for hF'_disj
  omega

/-- Tutte–Nash-Williams tree-packing theorem: if every partition of `V` into `r` parts
has at least `k * (r - 1)` crossing edges, then `M` has `k` pairwise-disjoint spanning trees. -/
theorem MGraph.tutte_nash_williams [Nonempty V] (k : ℕ) (hk : 0 < k)
    (hpart : ∀ c : V → Finset V,
      k * ((Finset.univ.image c).card - 1) ≤ (Finset.univ.filter fun e : E => c (M.u e) ≠ c (M.v e)).card) :
    ∃ T : Fin k → Finset E, (∀ i, M.IsForest (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i x y, M.Reach (T i) x y) := by
  let S : Finset (Fin k → Finset E) :=
    Finset.univ.filter fun F => (∀ j, M.IsForest (F j)) ∧ ∀ i j, i ≠ j → Disjoint (F i) (F j)
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => M.isForest_empty, ?_⟩⟩
    intro i j _; exact Finset.disjoint_empty_left _
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image S (fun F => ∑ j : Fin k, (F j).card) hS_ne
  obtain ⟨hfor, hdisj⟩ := (Finset.mem_filter.mp hF_mem).2
  have hmax : ∀ G : Fin k → Finset E, (∀ j, M.IsForest (G j)) →
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) →
      (∑ j : Fin k, (G j).card) ≤ ∑ j : Fin k, (F j).card := by
    intro G hGf hGd
    exact hF_max G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGf, hGd⟩)
  refine ⟨F, hfor, hdisj, ?_⟩
  by_contra hnot_span
  push Not at hnot_span
  obtain ⟨i0, x0, y0, hnr0⟩ := hnot_span
  have hnc_i0 : 2 ≤ M.numComps (F i0) := by
    have hne : M.compSet (F i0) x0 ≠ M.compSet (F i0) y0 := fun h =>
      hnr0 ((M.compSet_eq_iff (F i0) x0 y0).mp h)
    have hsub : ({M.compSet (F i0) x0, M.compSet (F i0) y0} : Finset (Finset V)) ⊆
        Finset.univ.image (M.compSet (F i0)) := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at h2
    exact h2
  -- Define R = edges that can reach Snk via ReflTransGen (DAdj F)
  let R : Finset E := Finset.univ.filter fun e =>
    ∃ s : E, M.IsSnk F s ∧ Relation.ReflTransGen (M.DAdj F) e s
  have hSrc_not_R : ∀ e : E, IsSrc F e → e ∉ R := by
    intro e hsrc heR
    obtain ⟨s, hsnk, hrt⟩ := (Finset.mem_filter.mp heR).2
    exact M.augPath_contradicts_max hfor hdisj hmax (M.exists_augPath_of_reflTransGen hsrc hsnk hrt)
  -- Key lemma: if e ∉ R, then for EVERY j : Fin k, Reach (F j \ R) (u e) (v e)!
  have hnotR_reach : ∀ e : E, e ∉ R → ∀ j : Fin k, M.Reach (F j \ R) (M.u e) (M.v e) := by
    intro e heR j
    by_cases heFj : e ∈ F j
    · exact M.reach_edge (Finset.mem_sdiff.mpr ⟨heFj, heR⟩)
    · have hreach_j : M.Reach (F j) (M.u e) (M.v e) := by
        by_contra hnr
        exact heR (Finset.mem_filter.mpr ⟨Finset.mem_univ e, e, ⟨j, heFj, hnr⟩, Relation.ReflTransGen.refl⟩)
      -- Take ZMod 2 path χ in F j from u e to v e!
      -- Actually, any edge x ∈ F j needed to connect u e to v e has ¬ Reach ((F j).erase x) (u e) (v e),
      -- so DAdj F e x, hence x ∉ R!
      -- Wait: simply check that every x ∈ F j ∩ R has Reach ((F j).erase x) (u e) (v e),
      -- and even simpler: use ZMod 2 cut on F j \ R!
      by_contra hnr_sub
      -- Wait: F j is a forest! Every edge x ∈ F j on the unique path P ⊆ F j between u e and v e
      -- satisfies ¬ Reach ((F j).erase x) (u e) (v e)!
      obtain ⟨χp, hsupp, hbd⟩ := M.reach_exists_zmod2_path hreach_j
      -- Support of χp is a subset of F j; show every x with χp x ≠ 0 is NOT in R!
      have hsupp_notR : ∀ x : E, χp x ≠ 0 → x ∈ F j \ R := by
        intro x hxn
        have hxF : x ∈ F j := hsupp x hxn
        refine Finset.mem_sdiff.mpr ⟨hxF, ?_⟩
        intro hxR
        -- Show ¬ Reach ((F j).erase x) (u e) (v e)!
        have hcut_x : ¬ M.Reach ((F j).erase x) (M.u e) (M.v e) := by
          intro hr_er
          obtain ⟨χq, hsupp_q, hbd_q⟩ := M.reach_exists_zmod2_path hr_er
          -- χp + χq is an even subgraph supported in F j with (χp + χq) x = χp x ≠ 0!
          have heven : M.IsEven (χp + χq) := by
            intro z
            have hs : (∑ f : E, if M.inc f z then (χp + χq) f else 0) =
                (∑ f : E, if M.inc f z then χp f else 0) + (∑ f : E, if M.inc f z then χq f else 0) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro f _; split_ifs <;> simp
            rw [hs, hbd z, hbd_q z, zmod2_add_self]
          have hsupp_pq : ∀ f, (χp + χq) f ≠ 0 → f ∈ F j := by
            intro f hf
            by_cases h1 : χp f ≠ 0
            · exact hsupp f h1
            · push Not at h1
              have h2 : χq f ≠ 0 := by simpa [h1] using hf
              exact Finset.mem_of_mem_erase (hsupp_q f h2)
          have hzero := M.not_exists_even_of_isForest (hfor j) heven hsupp_pq
          have hqx : χq x = 0 := by
            by_contra hqx_ne; exact (Finset.notMem_erase x (F j)) (hsupp_q x hqx_ne)
          have hval : (χp + χq) x = 0 := congrFun hzero x
          simp only [Pi.add_apply, hqx, add_zero] at hval
          exact hxn hval
        -- So DAdj F e x holds, contradicting e ∉ R since x ∈ R!
        obtain ⟨s, hsnk, hrt⟩ := (Finset.mem_filter.mp hxR).2
        exact heR (Finset.mem_filter.mpr ⟨Finset.mem_univ e, s, hsnk,
          Relation.ReflTransGen.head ⟨j, hxF, heFj, hreach_j, hcut_x⟩ hrt⟩)
      -- Now χp is supported in F j \ R and has boundary {u e, v e}, so u e and v e MUST be connected in F j \ R!
      let φ : V → ZMod 2 := fun z => if M.Reach (F j \ R) (M.u e) z then 1 else 0
      -- Evaluate ∑ f, χp f * (φ (u f) + φ (v f)) two ways!
      have hsum1 : (∑ f : E, χp f * (φ (M.u f) + φ (M.v f))) = 0 := by
        apply Finset.sum_eq_zero; intro f _
        by_cases hf0 : χp f = 0
        · simp [hf0]
        · have hf := hsupp_notR f hf0
          have hφeq : φ (M.u f) = φ (M.v f) := by
            have hiff : M.Reach (F j \ R) (M.u e) (M.u f) ↔ M.Reach (F j \ R) (M.u e) (M.v f) :=
              ⟨fun h => M.reach_trans h (M.reach_edge hf),
               fun h => M.reach_trans h (M.reach_symm (M.reach_edge hf))⟩
            simp [φ, hiff]
          rw [hφeq, zmod2_add_self, mul_zero]
      have hsum2 : (∑ f : E, χp f * (φ (M.u f) + φ (M.v f))) = φ (M.u e) + φ (M.v e) := by
        have h1 : ∀ f : E, χp f * (φ (M.u f) + φ (M.v f)) =
            ∑ z : V, (if M.inc f z then χp f else 0) * φ z := by
          intro f
          have hne := M.loopless f
          have hs : ∑ z : V, (if M.inc f z then χp f else 0) * φ z =
              ∑ z : V, ((if z = M.u f then χp f * φ z else 0) + (if z = M.v f then χp f * φ z else 0)) := by
            apply Finset.sum_congr rfl; intro z _
            unfold MGraph.inc
            by_cases hu : z = M.u f
            · subst hu; simp [hne]
            · by_cases hv : z = M.v f
              · subst hv; simp [hne.symm]
              · simp [hu, hv, Ne.symm hu, Ne.symm hv]
          rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp [mul_add]
        simp_rw [h1]
        rw [Finset.sum_comm]
        have hs2 : (∑ z : V, ∑ f : E, (if M.inc f z then χp f else 0) * φ z) =
            ∑ z : V, ((if z = M.u e then (1 : ZMod 2) else 0) + (if z = M.v e then 1 else 0)) * φ z := by
          apply Finset.sum_congr rfl; intro z _
          rw [← Finset.sum_mul, hbd z]
        rw [hs2]
        simp_rw [add_mul, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      have hφu : φ (M.u e) = 1 := by simp [φ, M.reach_refl]
      have hφv : φ (M.v e) = 0 := by simp [φ, hnr_sub]
      rw [hsum1, hφu, hφv, add_zero] at hsum2
      exact absurd hsum2 zero_ne_one
  -- Therefore ALL F j \ R have the EXACT SAME Reach relation as F ⟨0, hk⟩ \ R!
  let j0 : Fin k := ⟨0, hk⟩
  have hsame_reach : ∀ j : Fin k, ∀ x y : V, M.Reach (F j \ R) x y ↔ M.Reach (F j0 \ R) x y := by
    have himp : ∀ a b : Fin k, ∀ x y : V, M.Reach (F a \ R) x y → M.Reach (F b \ R) x y := by
      intro a b x y h
      induction h with
      | refl => exact M.reach_refl _ x
      | @tail p q _ hpq ih =>
        obtain ⟨e, he, hdir⟩ := hpq
        have he_notR : e ∉ R := (Finset.mem_sdiff.mp he).2
        have hrb := hnotR_reach e he_notR b
        rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact M.reach_trans ih (hu ▸ hv ▸ hrb)
        · exact M.reach_trans ih (hu ▸ hv ▸ M.reach_symm hrb)
    intro j x y
    exact ⟨himp j j0 x y, himp j0 j x y⟩
  -- Let c x := M.compSet (F j0 \ R) x, and r := M.numComps (F j0 \ R)
  let c : V → Finset V := M.compSet (F j0 \ R)
  let r : ℕ := M.numComps (F j0 \ R)
  have hr_eq : (Finset.univ.image c).card = r := rfl
  have hr_j : ∀ j : Fin k, M.numComps (F j \ R) = r := by
    intro j
    have hcomp_eq : M.compSet (F j \ R) = M.compSet (F j0 \ R) := by
      funext x; ext y; simp only [M.mem_compSet]; exact hsame_reach j x y
    simp only [r, MGraph.numComps, hcomp_eq]
  have hr_ge : ∀ j : Fin k, M.numComps (F j) ≤ r := by
    intro j
    rw [← hr_j j]
    exact M.numComps_le_of_reach_imp fun x y h => M.reach_mono Finset.sdiff_subset h
  -- Every crossing edge e (c (u e) ≠ c (v e)) is NOT in Src, and in fact belongs to ⋃ j, (F j ∩ R)!
  let cross : Finset E := Finset.univ.filter fun e => c (M.u e) ≠ c (M.v e)
  have hcross_sub : cross ⊆ Finset.univ.biUnion (fun j : Fin k => F j ∩ R) := by
    intro e he
    have hne : c (M.u e) ≠ c (M.v e) := (Finset.mem_filter.mp he).2
    have hnr : ¬ M.Reach (F j0 \ R) (M.u e) (M.v e) := fun h =>
      hne ((M.compSet_eq_iff (F j0 \ R) _ _).mpr h)
    have heR : e ∈ R := by
      by_contra he_notR
      exact hnr (hnotR_reach e he_notR j0)
    have hnot_src : ¬ IsSrc F e := fun hs => hSrc_not_R e hs heR
    unfold IsSrc at hnot_src
    push Not at hnot_src
    obtain ⟨j, hj⟩ := hnot_src
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr ⟨hj, heR⟩⟩
  have hcross_le : cross.card ≤ ∑ j : Fin k, (F j ∩ R).card :=
    (Finset.card_le_card hcross_sub).trans Finset.card_biUnion_le
  have hFjR_card : ∀ j : Fin k, (F j ∩ R).card = r - M.numComps (F j) := by
    intro j
    have h1 := M.forest_card_add_numComps (hfor j)
    have h2 := M.forest_card_add_numComps (M.isForest_subset (Finset.sdiff_subset (t := R)) (hfor j))
    rw [hr_j j] at h2
    have hsplit : (F j \ R).card + (F j ∩ R).card = (F j).card := Finset.card_sdiff_add_card_inter (F j) R
    have hle := hr_ge j
    omega
  have hsum_lt : (∑ j : Fin k, (F j ∩ R).card) < k * (r - 1) := by
    have hr2 : 2 ≤ r := le_trans hnc_i0 (hr_ge i0)
    have hterm : ∀ j : Fin k, (F j ∩ R).card ≤ r - 1 := by
      intro j
      rw [hFjR_card j]
      have hpos := M.numComps_pos (F j)
      omega
    have hterm_i0 : (F i0 ∩ R).card < r - 1 := by
      rw [hFjR_card i0]; omega
    calc (∑ j : Fin k, (F j ∩ R).card)
        < ∑ _j : Fin k, (r - 1) := Finset.sum_lt_sum (fun j _ => hterm j) ⟨i0, Finset.mem_univ i0, hterm_i0⟩
      _ = k * (r - 1) := by simp
  have hbound := hpart c
  rw [hr_eq] at hbound
  have hceq : (Finset.univ.filter fun e : E => c (M.u e) ≠ c (M.v e)).card = cross.card := rfl
  omega

end Basic


/- ### Part 3: Jaeger's 3-cycle cover theorem for 2-edge-connected multigraphs -/

section ThreeCover

variable {V E : Type} [Fintype V] [Fintype E]
variable (M : MGraph V E)

noncomputable def MGraph.cutEdges (A : Finset V) : Finset E :=
  Finset.univ.filter fun e => (M.u e ∈ A) ≠ (M.v e ∈ A)

def MGraph.IsThreeCover (χ : Fin 3 → E → ZMod 2) : Prop :=
  (∀ i : Fin 3, M.IsEven (χ i)) ∧ ∀ e : E, ∃ i : Fin 3, χ i e ≠ 0

lemma MGraph.cutEdges_compl (A : Finset V) : M.cutEdges (Finset.univ \ A) = M.cutEdges A := by
  ext e
  simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  by_cases hu : M.u e ∈ A <;> by_cases hv : M.v e ∈ A <;> simp [hu, hv]

omit [Fintype V] in
lemma MGraph.threeCover_normalize {χ : Fin 3 → E → ZMod 2} (hχ : M.IsThreeCover χ) (e0 : E) :
    ∃ χ' : Fin 3 → E → ZMod 2, M.IsThreeCover χ' ∧ χ' 0 e0 = 1 ∧ χ' 1 e0 = 0 ∧ χ' 2 e0 = 0 := by
  obtain ⟨heven, hcov⟩ := hχ
  obtain ⟨i0, hi0⟩ := hcov e0
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i0
  let ψ : Fin 3 → E → ZMod 2 := fun i => χ (σ i)
  have hψ_even : ∀ i, M.IsEven (ψ i) := fun i => heven (σ i)
  have hψ0 : ψ 0 e0 = 1 := zmod2_eq_one_of_ne_zero (by simpa [ψ, σ] using hi0)
  let χ' : Fin 3 → E → ZMod 2 := fun i =>
    if i = 0 then ψ 0
    else if ψ i e0 = 0 then ψ i else ψ i + ψ 0
  refine ⟨χ', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    dsimp [χ']
    split_ifs
    · exact hψ_even 0
    · exact hψ_even i
    · exact M.isEven_add (hψ_even i) (hψ_even 0)
  · intro e
    by_cases h0 : ψ 0 e ≠ 0
    · exact ⟨0, by simpa [χ'] using h0⟩
    · push Not at h0
      obtain ⟨j, hj⟩ := hcov e
      refine ⟨σ.symm j, ?_⟩
      have hψj : ψ (σ.symm j) e ≠ 0 := by simpa [ψ] using hj
      have hne0 : σ.symm j ≠ 0 := fun h => hψj (by rw [h]; exact h0)
      dsimp [χ']
      rw [if_neg hne0]
      split_ifs
      · exact hψj
      · simpa [Pi.add_apply, h0] using hψj
  · simp [χ', hψ0]
  · dsimp [χ']
    split_ifs with h1
    · exact h1
    · simp only [Pi.add_apply, zmod2_eq_one_of_ne_zero h1, hψ0, zmod2_add_self]
  · dsimp [χ']
    split_ifs with h2
    · exact h2
    · simp only [Pi.add_apply, zmod2_eq_one_of_ne_zero h2, hψ0, zmod2_add_self]

/-- Every 3-edge-connected finite loopless multigraph has a 3-cycle cover (via Tutte–Nash-Williams on `2M`). -/
lemma MGraph.threeCover_of_three_edge_connected [Nonempty V]
    (h3 : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 3 ≤ (M.cutEdges A).card) :
    ∃ χ : Fin 3 → E → ZMod 2, M.IsThreeCover χ := by
  let M2 : MGraph V (E × Fin 2) :=
    { u := fun p => M.u p.1, v := fun p => M.v p.1, loopless := fun p => M.loopless p.1 }
  have hpart : ∀ c : V → Finset V,
      3 * ((Finset.univ.image c).card - 1) ≤
        (Finset.univ.filter fun p : E × Fin 2 => c (M2.u p) ≠ c (M2.v p)).card := by
    intro c
    let parts : Finset (Finset V) := Finset.univ.image c
    by_cases h1 : parts.card ≤ 1
    · have : parts.card - 1 = 0 := by omega
      rw [show (Finset.univ.image c).card - 1 = 0 from this, mul_zero]
      exact Nat.zero_le _
    · have h2 : 2 ≤ parts.card := by omega
      let cross : Finset E := Finset.univ.filter fun e => c (M.u e) ≠ c (M.v e)
      have hpart_cut : ∀ p ∈ parts, 3 ≤ (M.cutEdges (Finset.univ.filter fun x => c x = p)).card := by
        intro p hp
        let Ap := Finset.univ.filter fun x : V => c x = p
        have hne : Ap.Nonempty := by
          rw [Finset.mem_image] at hp; obtain ⟨x, _, rfl⟩ := hp
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
        have hproper : Ap ≠ Finset.univ := by
          obtain ⟨q, hq, hqp⟩ : ∃ q ∈ parts, q ≠ p := by
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < parts.card)
            by_cases hap : a = p
            · exact ⟨b, hb, fun h => hab (hap.trans h.symm)⟩
            · exact ⟨a, ha, hap⟩
          rw [Finset.mem_image] at hq; obtain ⟨y, _, rfl⟩ := hq
          intro huniv
          have hy : y ∈ Ap := huniv ▸ Finset.mem_univ y
          exact hqp (Finset.mem_filter.mp hy).2
        exact h3 Ap hne hproper
      have hsum_ge : 3 * parts.card ≤
          ∑ p ∈ parts, (M.cutEdges (Finset.univ.filter fun x => c x = p)).card := by
        calc 3 * parts.card = ∑ _p ∈ parts, 3 := by simp [mul_comm]
          _ ≤ ∑ p ∈ parts, (M.cutEdges (Finset.univ.filter fun x => c x = p)).card :=
              Finset.sum_le_sum fun p hp => hpart_cut p hp
      have hdbl : (∑ p ∈ parts, (M.cutEdges (Finset.univ.filter fun x => c x = p)).card) =
          2 * cross.card := by
        have h1 : ∀ p ∈ parts,
            (M.cutEdges (Finset.univ.filter fun x => c x = p)).card =
            ∑ e : E, if (c (M.u e) = p) ≠ (c (M.v e) = p) then 1 else 0 := by
          intro p _
          unfold MGraph.cutEdges
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl; intro e _
          simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have h2 : ∀ e : E,
            (∑ p ∈ parts, if (c (M.u e) = p) ≠ (c (M.v e) = p) then (1 : ℕ) else 0) =
            if e ∈ cross then 2 else 0 := by
          intro e
          by_cases he : c (M.u e) = c (M.v e)
          · have hnot : e ∉ cross := by simp [cross, he]
            rw [if_neg hnot]
            apply Finset.sum_eq_zero; intro p _; simp [he]
          · have hmem : e ∈ cross := by simp [cross, he]
            rw [if_pos hmem]
            have hfilt : (parts.filter fun p => (c (M.u e) = p) ≠ (c (M.v e) = p)) =
                {c (M.u e), c (M.v e)} := by
              ext p
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro ⟨_, hne⟩
                by_cases hu : c (M.u e) = p
                · exact Or.inl hu.symm
                · by_cases hv : c (M.v e) = p
                  · exact Or.inr hv.symm
                  · exact absurd (by simp [hu, hv]) hne
              · rintro (rfl | rfl)
                · exact ⟨Finset.mem_image_of_mem c (Finset.mem_univ _), by simp; exact Ne.symm he⟩
                · exact ⟨Finset.mem_image_of_mem c (Finset.mem_univ _), by simp; exact he⟩
            rw [← Finset.card_filter, hfilt, Finset.card_pair he]
        simp_rw [h2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        have : Finset.univ.filter (fun e => e ∈ cross) = cross := by ext e; simp
        rw [this]
      have hm2_card : (Finset.univ.filter fun p : E × Fin 2 => c (M2.u p) ≠ c (M2.v p)).card =
          2 * cross.card := by
        have heq : (Finset.univ.filter fun p : E × Fin 2 => c (M2.u p) ≠ c (M2.v p)) =
            cross ×ˢ (Finset.univ : Finset (Fin 2)) := by
          ext ⟨e, b⟩; simp [M2, cross]
        rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      have hparts_eq : (Finset.univ.image c).card = parts.card := rfl
      omega
  obtain ⟨T, _, hdisj, hspan2⟩ := M2.tutte_nash_williams 3 (by decide) hpart
  let S : Fin 3 → Finset E := fun i => (T i).image Prod.fst
  have hspan : ∀ i : Fin 3, ∀ x y : V, M.Reach (S i) x y := by
    intro i x y
    have h := hspan2 i x y
    induction h with
    | refl => exact M.reach_refl _ x
    | @tail a b _ hab ih =>
      obtain ⟨p, hp, hdir⟩ := hab
      exact Relation.ReflTransGen.tail ih ⟨p.1, Finset.mem_image_of_mem Prod.fst hp, hdir⟩
  have hmiss : ∀ e : E, ∃ i : Fin 3, e ∉ S i := by
    intro e
    by_contra hall; push Not at hall
    have h0 := Finset.mem_image.mp (hall 0)
    have h1 := Finset.mem_image.mp (hall 1)
    have h2 := Finset.mem_image.mp (hall 2)
    obtain ⟨⟨e0, b0⟩, hb0, rfl⟩ := h0
    obtain ⟨⟨e1, b1⟩, hb1, he1⟩ := h1
    obtain ⟨⟨e2, b2⟩, hb2, he2⟩ := h2
    dsimp only at he1 he2; subst he1; subst he2
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
    · exact Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hb0 hb1
    · exact Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hb0 hb1
    · exact Finset.disjoint_left.mp (hdisj 0 2 (by decide)) hb0 hb2
    · exact Finset.disjoint_left.mp (hdisj 1 2 (by decide)) hb1 hb2
    · exact Finset.disjoint_left.mp (hdisj 1 2 (by decide)) hb1 hb2
    · exact Finset.disjoint_left.mp (hdisj 0 2 (by decide)) hb0 hb2
    · exact Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hb0 hb1
    · exact Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hb0 hb1
  -- For each i : Fin 3, construct an even subgraph χ i covering Finset.univ \ S i
  have hcover_i : ∀ i : Fin 3, ∃ χi : E → ZMod 2, M.IsEven χi ∧ ∀ e ∉ S i, χi e ≠ 0 := by
    intro i
    let fund : E → E → ZMod 2 := fun e =>
      if he : e ∉ S i then (M.exists_fund_cycle he (hspan i (M.u e) (M.v e))).choose else 0
    have hfund_spec : ∀ e (he : e ∉ S i),
        M.IsEven (fund e) ∧ fund e e = 1 ∧ ∀ f, fund e f ≠ 0 → f = e ∨ f ∈ S i := by
      intro e he
      simpa [fund, he] using (M.exists_fund_cycle he (hspan i (M.u e) (M.v e))).choose_spec
    refine ⟨fun f => ∑ e ∈ Finset.univ \ S i, fund e f, ?_, ?_⟩
    · apply M.isEven_sum
      intro e he
      exact (hfund_spec e (Finset.mem_sdiff.mp he).2).1
    · intro f hf
      have hf_mem : f ∈ Finset.univ \ S i := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩
      dsimp only
      rw [Finset.sum_eq_single f]
      · rw [(hfund_spec f hf).2.1]; exact one_ne_zero
      · intro e he hef
        have he_not : e ∉ S i := (Finset.mem_sdiff.mp he).2
        by_contra hne
        rcases (hfund_spec e he_not).2.2 f hne with rfl | hfS
        · exact hef rfl
        · exact hf hfS
      · intro h; exact absurd hf_mem h
  choose χ hχ using hcover_i
  refine ⟨χ, fun i => (hχ i).1, fun e => ?_⟩
  obtain ⟨i, hi⟩ := hmiss e
  exact ⟨i, (hχ i).2 e hi⟩

end ThreeCover

/-- Main multigraph theorem: every 2-edge-connected finite loopless multigraph has a 3-cycle cover. -/
theorem threeCover_of_two_edge_connected :
    ∀ (n : ℕ) (V E : Type) [Fintype V] [Fintype E] (M : MGraph V E),
      Fintype.card V = n →
      (∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 2 ≤ (M.cutEdges A).card) →
      ∃ χ : Fin 3 → E → ZMod 2, M.IsThreeCover χ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V E _ _ M hcard h2ec
    by_cases hn1 : n ≤ 1
    · -- No edges possible since M is loopless
      refine ⟨fun _ _ => 0, fun _ => M.isEven_zero, fun e => ?_⟩
      have hlt : 1 < Fintype.card V :=
        Fintype.one_lt_card_iff.mpr ⟨M.u e, M.v e, M.loopless e⟩
      omega
    · by_cases hn2 : n = 2
      · -- Exactly 2 vertices: every edge connects them!
        have hcard2 : Fintype.card V = 2 := by omega
        obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
        have huniv : ({a, b} : Finset V) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_pair hab, hcard2]
        have hinc_all : ∀ e : E, ∀ x : V, M.inc e x := by
          intro e x
          have hmem : ∀ w : V, w = a ∨ w = b := by
            intro w
            have : w ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ w
            simpa using this
          have hne := M.loopless e
          rcases hmem (M.u e) with hu | hu <;> rcases hmem (M.v e) with hv | hv <;>
            rcases hmem x with hx | hx
          · exact absurd (hu.trans hv.symm) hne
          · exact absurd (hu.trans hv.symm) hne
          · exact Or.inl (hu.trans hx.symm)
          · exact Or.inr (hv.trans hx.symm)
          · exact Or.inr (hv.trans hx.symm)
          · exact Or.inl (hu.trans hx.symm)
          · exact absurd (hu.trans hv.symm) hne
          · exact absurd (hu.trans hv.symm) hne
        have heven_iff : ∀ φ : E → ZMod 2, M.IsEven φ ↔ (∑ e : E, φ e) = 0 := by
          intro φ
          constructor
          · intro h; simpa [hinc_all] using h a
          · intro h x; simpa [hinc_all] using h
        have hE2 : 2 ≤ Fintype.card E := by
          have hcut := h2ec {a} (Finset.singleton_nonempty a) (by
            intro h; have hb : b ∈ ({a} : Finset V) := h ▸ Finset.mem_univ b
            exact hab (Finset.mem_singleton.mp hb).symm)
          calc 2 ≤ (M.cutEdges {a}).card := hcut
            _ ≤ (Finset.univ : Finset E).card := Finset.card_le_univ _
            _ = Fintype.card E := Finset.card_univ
        by_cases hpar : Even (Fintype.card E)
        · refine ⟨fun i _ => if i = 0 then 1 else 0, ?_, fun e => ⟨0, by simp⟩⟩
          intro i
          rw [heven_iff]
          by_cases hi : i = 0
          · subst hi
            simp only [↓reduceIte]
            obtain ⟨k, hk⟩ := hpar
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hk]
            push_cast; exact zmod2_add_self (k : ZMod 2)
          · simp [hi]
        · have hodd : Odd (Fintype.card E) := Nat.not_even_iff_odd.mp hpar
          obtain ⟨k, hk⟩ := hodd
          have hE3 : 3 ≤ Fintype.card E := by omega
          obtain ⟨e1, e2, he12⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card E)
          let χ : Fin 3 → E → ZMod 2 := fun i e =>
            if i = 0 then (if e = e1 then 0 else 1)
            else if i = 1 then (if e = e1 ∨ e = e2 then 1 else 0)
            else 0
          refine ⟨χ, ?_, fun e => ?_⟩
          · intro i
            rw [heven_iff]
            by_cases hi0 : i = 0
            · subst hi0
              have hχ0 : ∀ e : E, χ 0 e = if e = e1 then 0 else 1 := fun e => by simp [χ]
              simp_rw [hχ0]
              have hs : (∑ e : E, if e = e1 then (0 : ZMod 2) else 1) =
                  (∑ e : E, (1 : ZMod 2)) - 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1), if_pos rfl, zero_add]
                have hrest : (∑ e ∈ Finset.univ.erase e1, if e = e1 then (0 : ZMod 2) else 1) =
                    ∑ _e ∈ Finset.univ.erase e1, (1 : ZMod 2) :=
                  Finset.sum_congr rfl fun e he => if_neg (Finset.ne_of_mem_erase he)
                rw [hrest, Finset.sum_const, Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ,
                  nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
                have hpos : 1 ≤ Fintype.card E := by omega
                rw [Nat.cast_sub hpos]; simp
              rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hk]
              push_cast
              have h2k : (2 : ZMod 2) * (k : ZMod 2) = 0 := by
                rw [two_mul, zmod2_add_self]
              rw [h2k, zero_add, sub_self]
            · by_cases hi1 : i = 1
              · subst hi1
                have hχ1 : ∀ e : E, χ 1 e = if e = e1 ∨ e = e2 then 1 else 0 := fun e => by
                  dsimp [χ]
                simp_rw [hχ1]
                have hfilt : (Finset.univ.filter fun e : E => e = e1 ∨ e = e2) = {e1, e2} := by
                  ext e; simp
                rw [← Finset.sum_filter, hfilt, Finset.sum_pair he12, zmod2_add_self]
              · have hχ2 : ∀ e : E, χ i e = 0 := fun e => by simp [χ, hi0, hi1]
                simp [hχ2]
          · by_cases he : e = e1
            · exact ⟨1, by simp [χ, he]⟩
            · exact ⟨0, by simp [χ, he]⟩
      · -- n ≥ 3!
        have hn3 : 3 ≤ n := by omega
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        by_cases h3ec : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 3 ≤ (M.cutEdges A).card
        · exact M.threeCover_of_three_edge_connected h3ec
        · push Not at h3ec
          obtain ⟨A0, hA0_ne, hA0_pr, hA0_lt⟩ := h3ec
          have hA0_eq2 : (M.cutEdges A0).card = 2 := by
            have := h2ec A0 hA0_ne hA0_pr; omega
          -- Swap A0 with univ \ A0 if needed so A.card ≤ (univ \ A).card
          have hchooseA : ∃ A : Finset V, A.Nonempty ∧ A ≠ Finset.univ ∧ (M.cutEdges A).card = 2 ∧
              A.card ≤ (Finset.univ \ A).card := by
            by_cases hle : A0.card ≤ (Finset.univ \ A0).card
            · exact ⟨A0, hA0_ne, hA0_pr, hA0_eq2, hle⟩
            · refine ⟨Finset.univ \ A0, ?_, ?_, ?_, ?_⟩
              · rw [Finset.nonempty_iff_ne_empty]; intro h
                apply hA0_pr; ext x; simp only [Finset.mem_univ, iff_true]
                by_contra hx; exact Finset.notMem_empty x (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
              · intro h
                obtain ⟨x, hx⟩ := hA0_ne
                have : x ∈ Finset.univ \ A0 := h.symm ▸ Finset.mem_univ x
                exact (Finset.mem_sdiff.mp this).2 hx
              · rw [M.cutEdges_compl]; exact hA0_eq2
              · have hcompl : Finset.univ \ (Finset.univ \ A0) = A0 := by ext x; simp
                rw [hcompl]; omega
          obtain ⟨A, hA_ne, hA_pr, hA_cut2, hA_le⟩ := hchooseA
          obtain ⟨e1, e2, he12, hcut_eq⟩ := Finset.card_eq_two.mp hA_cut2
          have hA_card_pos : 1 ≤ A.card := Finset.card_pos.mpr hA_ne
          have hB_card : A.card + (Finset.univ \ A).card = n := by
            have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) A
            rw [Finset.univ_inter, Finset.card_univ, hcard] at this; omega
          by_cases hA1 : A.card = 1
          · -- Subcase A = {x}: vertex x has degree 2, incident only to e1, e2!
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
            have hinc_x_iff : ∀ e : E, M.inc e x ↔ e = e1 ∨ e = e2 := by
              intro e
              have he_cut : e ∈ M.cutEdges {x} ↔ M.inc e x := by
                simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, MGraph.inc]
                have hne := M.loopless e
                by_cases hu : M.u e = x <;> by_cases hv : M.v e = x <;> simp [hu, hv]
                exact absurd (hu.trans hv.symm) hne
              rw [← he_cut, hcut_eq]; simp
            let other (e : E) : V := if M.u e = x then M.v e else M.u e
            have hother_ne : ∀ e : E, M.inc e x → other e ≠ x := by
              intro e hinc
              dsimp [other]
              split_ifs with hu
              · exact fun hv => M.loopless e (hu.trans hv.symm)
              · rcases hinc with hu' | hv'
                · exact absurd hu' hu
                · exact hu
            have hother_inc : ∀ e : E, M.inc e x → ∀ w : V, M.inc e w ↔ w = x ∨ w = other e := by
              intro e hinc w
              dsimp [other]
              unfold MGraph.inc at hinc ⊢
              split_ifs with hu
              · rw [hu]; tauto
              · rcases hinc with hu' | hv'
                · exact absurd hu' hu
                · rw [hv']; tauto
            let y1 := other e1
            let y2 := other e2
            have hy1_ne : y1 ≠ x := hother_ne e1 ((hinc_x_iff e1).mpr (Or.inl rfl))
            have hy2_ne : y2 ≠ x := hother_ne e2 ((hinc_x_iff e2).mpr (Or.inr rfl))
            let V' := {w : V // w ≠ x}
            have hV'_card : Fintype.card V' = n - 1 := by
              have := Fintype.card_subtype_compl (fun w : V => w = x)
              simp only [Fintype.card_unique, hcard] at this
              exact this
            let Erem := {e : E // e ≠ e1 ∧ e ≠ e2}
            have hrem_u : ∀ e : Erem, M.u e.1 ≠ x := fun e hu => by
              rcases (hinc_x_iff e.1).mp (Or.inl hu) with h | h
              · exact e.2.1 h
              · exact e.2.2 h
            have hrem_v : ∀ e : Erem, M.v e.1 ≠ x := fun e hv => by
              rcases (hinc_x_iff e.1).mp (Or.inr hv) with h | h
              · exact e.2.1 h
              · exact e.2.2 h
            by_cases hy12 : y1 = y2
            · -- Parallel edges e1, e2 between x and y1! Delete x, e1, e2!
              let M' : MGraph V' Erem :=
                { u := fun e => ⟨M.u e.1, hrem_u e⟩
                  v := fun e => ⟨M.v e.1, hrem_v e⟩
                  loopless := fun e h => M.loopless e.1 (congrArg Subtype.val h) }
              have hM'_2ec : ∀ S : Finset V', S.Nonempty → S ≠ Finset.univ → 2 ≤ (M'.cutEdges S).card := by
                intro S hS_ne hS_pr
                let SV : Finset V := S.image Subtype.val
                have hx_not_SV : x ∉ SV := by
                  intro h; rw [Finset.mem_image] at h; obtain ⟨w, _, hw⟩ := h; exact w.2 hw
                let Slift : Finset V := if y1 ∈ SV then insert x SV else SV
                have hSlift_ne : Slift.Nonempty := by
                  obtain ⟨w, hw⟩ := hS_ne
                  dsimp [Slift]; split_ifs
                  · exact ⟨x, Finset.mem_insert_self x SV⟩
                  · exact ⟨w.1, Finset.mem_image_of_mem _ hw⟩
                have hSlift_pr : Slift ≠ Finset.univ := by
                  obtain ⟨w, hw⟩ : ∃ w : V', w ∉ S := by
                    by_contra hall; push Not at hall
                    exact hS_pr (Finset.eq_univ_iff_forall.mpr hall)
                  intro huniv
                  have hw_mem : w.1 ∈ Slift := huniv ▸ Finset.mem_univ w.1
                  have hw_SV : w.1 ∈ SV := by
                    dsimp [Slift] at hw_mem; split_ifs at hw_mem
                    · rcases Finset.mem_insert.mp hw_mem with hwx | h
                      · exact absurd hwx w.2
                      · exact h
                    · exact hw_mem
                  rw [Finset.mem_image] at hw_SV
                  obtain ⟨w', hw'S, hw'eq⟩ := hw_SV
                  exact hw (Subtype.ext hw'eq ▸ hw'S)
                have hcut_lift := h2ec Slift hSlift_ne hSlift_pr
                -- Every edge in M.cutEdges Slift is neither e1 nor e2, so embeds into M'.cutEdges S!
                have hnot12 : ∀ e ∈ M.cutEdges Slift, e ≠ e1 ∧ e ≠ e2 := by
                  intro e he
                  have hcr := (Finset.mem_filter.mp he).2
                  have hsame : ∀ f : E, M.inc f x → other f = y1 → (M.u f ∈ Slift) = (M.v f ∈ Slift) := by
                    intro f hf hoth
                    have hx_mem : (x ∈ Slift) ↔ (y1 ∈ SV) := by
                      dsimp [Slift]; split_ifs with hy
                      · simp [hy]
                      · simp [hy, hx_not_SV]
                    have hy_mem : (y1 ∈ Slift) ↔ (y1 ∈ SV) := by
                      dsimp [Slift]; split_ifs with hy
                      · simp [hy]
                      · simp [hy]
                    have hu_or : M.u f = x ∧ M.v f = y1 ∨ M.u f = y1 ∧ M.v f = x := by
                      dsimp [other] at hoth; split_ifs at hoth with hu
                      · exact Or.inl ⟨hu, hoth⟩
                      · rcases hf with hu' | hv'
                        · exact absurd hu' hu
                        · exact Or.inr ⟨hoth, hv'⟩
                    rcases hu_or with ⟨hu, hv⟩ | ⟨hu, hv⟩
                    · rw [hu, hv]; exact propext (hx_mem.trans hy_mem.symm)
                    · rw [hu, hv]; exact propext (hy_mem.trans hx_mem.symm)
                  constructor
                  · intro h; rw [h] at hcr; exact hcr (hsame e1 ((hinc_x_iff e1).mpr (Or.inl rfl)) rfl)
                  · intro h; rw [h] at hcr; exact hcr (hsame e2 ((hinc_x_iff e2).mpr (Or.inr rfl)) hy12.symm)
                have hcard_le : (M.cutEdges Slift).card ≤ (M'.cutEdges S).card := by
                  have hsub : M.cutEdges Slift ⊆ (M'.cutEdges S).image Subtype.val := by
                    intro e he
                    have hne12 := hnot12 e he
                    refine Finset.mem_image.mpr ⟨⟨e, hne12⟩, ?_, rfl⟩
                    simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                    have hiff : ∀ w : V', (w ∈ S) ↔ (w.1 ∈ Slift) := by
                      intro w
                      have h1 : w ∈ S ↔ w.1 ∈ SV := by
                        simp only [SV, Finset.mem_image]
                        exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨w', hw', hweq⟩ => Subtype.ext hweq ▸ hw'⟩
                      rw [h1]; dsimp [Slift]; split_ifs
                      · simp [w.2]
                      · rfl
                    simpa [M', hiff] using he
                  exact (Finset.card_le_card hsub).trans Finset.card_image_le
                omega
              obtain ⟨χ', hχ'_even, hχ'_cov⟩ := ih (n - 1) (by omega) V' Erem M' hV'_card hM'_2ec
              let χ : Fin 3 → E → ZMod 2 := fun i e =>
                if h : e ≠ e1 ∧ e ≠ e2 then χ' i ⟨e, h⟩
                else if i = 0 then 1 else 0
              refine ⟨χ, ?_, ?_⟩
              · intro i w
                by_cases hwx : w = x
                · rw [hwx]
                  have hfilt : (∑ e : E, if M.inc e x then χ i e else 0) = χ i e1 + χ i e2 := by
                    have hset : (Finset.univ.filter fun e : E => M.inc e x) = {e1, e2} := by
                      ext e; simp [hinc_x_iff]
                    rw [← Finset.sum_filter, hset, Finset.sum_pair he12]
                  rw [hfilt]; dsimp [χ]
                  rw [dif_neg (by simp), dif_neg (by simp)]
                  split_ifs <;> simp [zmod2_add_self]
                · -- Sum over E decomposes into {e1, e2} and Erem!
                  have hdecomp : (∑ e : E, if M.inc e w then χ i e else 0) =
                      (if M.inc e1 w then χ i e1 else 0) + (if M.inc e2 w then χ i e2 else 0) +
                      (∑ e : Erem, if M'.inc e ⟨w, hwx⟩ then χ' i e else 0) := by
                    have hsum_erem : (∑ e : Erem, if M'.inc e ⟨w, hwx⟩ then χ' i e else 0) =
                        ∑ e ∈ (Finset.univ.erase e1).erase e2, if M.inc e w then χ i e else 0 := by
                      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
                      · intro e _; simp [e.2.1, e.2.2]
                      · intro a _ b _ h; exact Subtype.ext h
                      · intro e he
                        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
                        exact ⟨⟨e, he.2, he.1⟩, Finset.mem_univ _, rfl⟩
                      · intro e _
                        have hinc_eq : M'.inc e ⟨w, hwx⟩ ↔ M.inc e.1 w := by
                          change (⟨M.u e.1, hrem_u e⟩ : V') = ⟨w, hwx⟩ ∨ (⟨M.v e.1, hrem_v e⟩ : V') = ⟨w, hwx⟩ ↔
                            M.u e.1 = w ∨ M.v e.1 = w
                          simp only [Subtype.mk.injEq]
                        simp [χ, e.2.1, e.2.2, hinc_eq]
                    rw [hsum_erem]
                    have he2_mem : e2 ∈ Finset.univ.erase e1 := Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e2⟩
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1),
                      ← Finset.add_sum_erase _ _ he2_mem]
                    ring
                  rw [hdecomp, hχ'_even i ⟨w, hwx⟩, add_zero]
                  have hinc1 : M.inc e1 w ↔ w = y1 := by
                    have h := hother_inc e1 ((hinc_x_iff e1).mpr (Or.inl rfl)) w
                    change M.inc e1 w ↔ w = x ∨ w = y1 at h
                    rw [h]; simp [hwx]
                  have hinc2 : M.inc e2 w ↔ w = y1 := by
                    have h := hother_inc e2 ((hinc_x_iff e2).mpr (Or.inr rfl)) w
                    change M.inc e2 w ↔ w = x ∨ w = y2 at h
                    rw [h, ← hy12]; simp [hwx]
                  simp only [hinc1, hinc2]
                  by_cases hwy : w = y1
                  · rw [if_pos hwy, if_pos hwy]
                    dsimp [χ]
                    rw [dif_neg (by simp), dif_neg (by simp)]
                    split_ifs <;> simp [zmod2_add_self]
                  · rw [if_neg hwy, if_neg hwy, add_zero]
              · intro e
                by_cases h : e ≠ e1 ∧ e ≠ e2
                · obtain ⟨i, hi⟩ := hχ'_cov ⟨e, h⟩
                  exact ⟨i, by simpa [χ, h] using hi⟩
                · exact ⟨0, by simp [χ, h]⟩
            · -- Distinct neighbors y1 ≠ y2! Suppress x by adding dummy edge `none` between y1 and y2!
              let M' : MGraph V' (Option Erem) :=
                { u := fun e => match e with
                    | none => ⟨y1, hy1_ne⟩
                    | some f => ⟨M.u f.1, hrem_u f⟩
                  v := fun e => match e with
                    | none => ⟨y2, hy2_ne⟩
                    | some f => ⟨M.v f.1, hrem_v f⟩
                  loopless := fun e => by
                    cases e with
                    | none => exact fun h => hy12 (congrArg Subtype.val h)
                    | some f => exact fun h => M.loopless f.1 (congrArg Subtype.val h) }
              have hM'_2ec : ∀ S : Finset V', S.Nonempty → S ≠ Finset.univ → 2 ≤ (M'.cutEdges S).card := by
                intro S hS_ne hS_pr
                let SV : Finset V := S.image Subtype.val
                have hx_not_SV : x ∉ SV := by
                  intro h; rw [Finset.mem_image] at h; obtain ⟨w, _, hw⟩ := h; exact w.2 hw
                have hSV_iff : ∀ w : V', w ∈ S ↔ w.1 ∈ SV := by
                  intro w; simp only [SV, Finset.mem_image]
                  exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨w', hw', heq⟩ => Subtype.ext heq ▸ hw'⟩
                by_cases hsame12 : (y1 ∈ SV) = (y2 ∈ SV)
                · let Slift : Finset V := if y1 ∈ SV then insert x SV else SV
                  have hSlift_ne : Slift.Nonempty := by
                    obtain ⟨w, hw⟩ := hS_ne
                    dsimp [Slift]; split_ifs
                    · exact ⟨x, Finset.mem_insert_self x SV⟩
                    · exact ⟨w.1, Finset.mem_image_of_mem _ hw⟩
                  have hSlift_pr : Slift ≠ Finset.univ := by
                    obtain ⟨w, hw⟩ : ∃ w : V', w ∉ S := by
                      by_contra hall; push Not at hall; exact hS_pr (Finset.eq_univ_iff_forall.mpr hall)
                    intro huniv
                    have hw_mem : w.1 ∈ Slift := huniv ▸ Finset.mem_univ w.1
                    have hw_SV : w.1 ∈ SV := by
                      dsimp [Slift] at hw_mem; split_ifs at hw_mem
                      · rcases Finset.mem_insert.mp hw_mem with hwx | h
                        · exact absurd hwx w.2
                        · exact h
                      · exact hw_mem
                    exact hw ((hSV_iff w).mpr hw_SV)
                  have hcut_lift := h2ec Slift hSlift_ne hSlift_pr
                  have hnot12 : ∀ e ∈ M.cutEdges Slift, e ≠ e1 ∧ e ≠ e2 := by
                    intro e he
                    have hcr := (Finset.mem_filter.mp he).2
                    have hsame : ∀ f : E, M.inc f x → (other f ∈ SV ↔ y1 ∈ SV) →
                        (M.u f ∈ Slift) = (M.v f ∈ Slift) := by
                      intro f hf hoth_iff
                      have hx_mem : (x ∈ Slift) ↔ (y1 ∈ SV) := by
                        dsimp [Slift]; split_ifs with hy <;> simp [hy, hx_not_SV]
                      have hy_mem : (other f ∈ Slift) ↔ (y1 ∈ SV) := by
                        have hne_f := hother_ne f hf
                        dsimp [Slift]; split_ifs with hy
                        · simp [hne_f, hoth_iff, hy]
                        · exact hoth_iff
                      have hu_or : M.u f = x ∧ M.v f = other f ∨ M.u f = other f ∧ M.v f = x := by
                        dsimp [other]; split_ifs with hu
                        · exact Or.inl ⟨hu, rfl⟩
                        · rcases hf with hu' | hv'
                          · exact absurd hu' hu
                          · exact Or.inr ⟨rfl, hv'⟩
                      rcases hu_or with ⟨hu, hv⟩ | ⟨hu, hv⟩
                      · rw [hu, hv]; exact propext (hx_mem.trans hy_mem.symm)
                      · rw [hu, hv]; exact propext (hy_mem.trans hx_mem.symm)
                    constructor
                    · intro h; rw [h] at hcr; exact hcr (hsame e1 ((hinc_x_iff e1).mpr (Or.inl rfl)) Iff.rfl)
                    · intro h; rw [h] at hcr; exact hcr (hsame e2 ((hinc_x_iff e2).mpr (Or.inr rfl)) (by rw [← hsame12]))
                  have hcard_le : (M.cutEdges Slift).card ≤ (M'.cutEdges S).card := by
                    have hsub : M.cutEdges Slift ⊆ (M'.cutEdges S).image (fun oe => match oe with | none => e1 | some f => f.1) := by
                      intro e he
                      have hne12 := hnot12 e he
                      refine Finset.mem_image.mpr ⟨some ⟨e, hne12⟩, ?_, rfl⟩
                      simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                      have hiff : ∀ w : V', (w ∈ S) ↔ (w.1 ∈ Slift) := by
                        intro w; rw [hSV_iff]; dsimp [Slift]; split_ifs
                        · simp [w.2]
                        · rfl
                      simpa [M', hiff] using he
                    exact (Finset.card_le_card hsub).trans Finset.card_image_le
                  omega
                · -- y1 and y2 are on OPPOSITE sides of SV! So `none ∈ M'.cutEdges S`!
                  have hnone_mem : (none : Option Erem) ∈ M'.cutEdges S := by
                    simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, M']
                    simpa [hSV_iff] using hsame12
                  have hSV_ne : SV.Nonempty := by
                    obtain ⟨w, hw⟩ := hS_ne; exact ⟨w.1, Finset.mem_image_of_mem _ hw⟩
                  have hSV_pr : SV ≠ Finset.univ := fun h => hx_not_SV (h ▸ Finset.mem_univ x)
                  have hcut_SV := h2ec SV hSV_ne hSV_pr
                  -- At most ONE of e1, e2 is in M.cutEdges SV (since x ∉ SV and (y1 ∈ SV) ≠ (y2 ∈ SV))!
                  have hex_other : ∃ e ∈ M.cutEdges SV, e ≠ e1 ∧ e ≠ e2 := by
                    by_contra hall; push Not at hall
                    have hsub12 : M.cutEdges SV ⊆ {e1, e2} := by
                      intro e he
                      by_cases h1 : e = e1
                      · simp [h1]
                      · simp [hall e he h1]
                    have hboth : e1 ∈ M.cutEdges SV ∧ e2 ∈ M.cutEdges SV := by
                      have hcard2 : (M.cutEdges SV).card = 2 := by
                        have := Finset.card_le_card hsub12
                        rw [Finset.card_pair he12] at this; omega
                      have heq : M.cutEdges SV = {e1, e2} :=
                        Finset.eq_of_subset_of_card_le hsub12 (by rw [Finset.card_pair he12]; omega)
                      rw [heq]; simp
                    have hside : ∀ f : E, M.inc f x → (f ∈ M.cutEdges SV ↔ other f ∈ SV) := by
                      intro f hf
                      simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                      dsimp [other]; split_ifs with hu
                      · rw [hu]; simp [hx_not_SV]
                      · rcases hf with hu' | hv'
                        · exact absurd hu' hu
                        · rw [hv']; simp [hx_not_SV]
                    have hy1_in : y1 ∈ SV := (hside e1 ((hinc_x_iff e1).mpr (Or.inl rfl))).mp hboth.1
                    have hy2_in : y2 ∈ SV := (hside e2 ((hinc_x_iff e2).mpr (Or.inr rfl))).mp hboth.2
                    exact hsame12 (by simp [hy1_in, hy2_in])
                  obtain ⟨f0, hf0_cut, hf0_ne1, hf0_ne2⟩ := hex_other
                  have hsome_mem : some ⟨f0, hf0_ne1, hf0_ne2⟩ ∈ M'.cutEdges S := by
                    simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hf0_cut ⊢
                    simpa [M', hSV_iff] using hf0_cut
                  have hpair : ({none, some ⟨f0, hf0_ne1, hf0_ne2⟩} : Finset (Option Erem)) ⊆ M'.cutEdges S := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption
                  calc 2 = ({none, some ⟨f0, hf0_ne1, hf0_ne2⟩} : Finset (Option Erem)).card :=
                        (Finset.card_pair (by simp)).symm
                    _ ≤ (M'.cutEdges S).card := Finset.card_le_card hpair
              obtain ⟨χ', hχ'_even, hχ'_cov⟩ := ih (n - 1) (by omega) V' (Option Erem) M' hV'_card hM'_2ec
              let χ : Fin 3 → E → ZMod 2 := fun i e =>
                if h : e ≠ e1 ∧ e ≠ e2 then χ' i (some ⟨e, h⟩) else χ' i none
              refine ⟨χ, ?_, ?_⟩
              · intro i w
                by_cases hwx : w = x
                · rw [hwx]
                  have hs : (∑ e : E, if M.inc e x then χ i e else 0) = χ i e1 + χ i e2 := by
                    have hset : (Finset.univ.filter fun e : E => M.inc e x) = {e1, e2} := by
                      ext e; simp [hinc_x_iff]
                    rw [← Finset.sum_filter, hset, Finset.sum_pair he12]
                  rw [hs]; dsimp [χ]
                  rw [dif_neg (by simp), dif_neg (by simp), zmod2_add_self]
                · have hdecomp : (∑ e : E, if M.inc e w then χ i e else 0) =
                      (if M.inc e1 w then χ' i none else 0) + (if M.inc e2 w then χ' i none else 0) +
                      (∑ e : Erem, if M'.inc (some e) ⟨w, hwx⟩ then χ' i (some e) else 0) := by
                    have hsum_erem : (∑ e : Erem, if M'.inc (some e) ⟨w, hwx⟩ then χ' i (some e) else 0) =
                        ∑ e ∈ (Finset.univ.erase e1).erase e2, if M.inc e w then χ i e else 0 := by
                      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
                      · intro e _; simp [e.2.1, e.2.2]
                      · intro a _ b _ h; exact Subtype.ext h
                      · intro e he
                        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at he
                        exact ⟨⟨e, he.2, he.1⟩, Finset.mem_univ _, rfl⟩
                      · intro e _
                        have hinc_eq : M'.inc (some e) ⟨w, hwx⟩ ↔ M.inc e.1 w := by
                          change (⟨M.u e.1, hrem_u e⟩ : V') = ⟨w, hwx⟩ ∨ (⟨M.v e.1, hrem_v e⟩ : V') = ⟨w, hwx⟩ ↔
                            M.u e.1 = w ∨ M.v e.1 = w
                          simp only [Subtype.mk.injEq]
                        simp [χ, e.2.1, e.2.2, hinc_eq]
                    rw [hsum_erem]
                    have he2_mem : e2 ∈ Finset.univ.erase e1 := Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e2⟩
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1),
                      ← Finset.add_sum_erase _ _ he2_mem]
                    have h1 : χ i e1 = χ' i none := by simp [χ]
                    have h2 : χ i e2 = χ' i none := by simp [χ]
                    rw [h1, h2]; ring
                  have hM'_sum : (∑ oe : Option Erem, if M'.inc oe ⟨w, hwx⟩ then χ' i oe else 0) =
                      (if M'.inc none ⟨w, hwx⟩ then χ' i none else 0) +
                      (∑ e : Erem, if M'.inc (some e) ⟨w, hwx⟩ then χ' i (some e) else 0) :=
                    Fintype.sum_option _
                  have h0 := hχ'_even i ⟨w, hwx⟩
                  rw [hM'_sum] at h0
                  have hinc1 : M.inc e1 w ↔ w = y1 := by
                    have h := hother_inc e1 ((hinc_x_iff e1).mpr (Or.inl rfl)) w
                    change M.inc e1 w ↔ w = x ∨ w = y1 at h
                    rw [h]; simp [hwx]
                  have hinc2 : M.inc e2 w ↔ w = y2 := by
                    have h := hother_inc e2 ((hinc_x_iff e2).mpr (Or.inr rfl)) w
                    change M.inc e2 w ↔ w = x ∨ w = y2 at h
                    rw [h]; simp [hwx]
                  have hinc_none : M'.inc none ⟨w, hwx⟩ ↔ w = y1 ∨ w = y2 := by
                    change (⟨y1, hy1_ne⟩ : V') = ⟨w, hwx⟩ ∨ (⟨y2, hy2_ne⟩ : V') = ⟨w, hwx⟩ ↔ w = y1 ∨ w = y2
                    simp only [Subtype.mk.injEq]
                    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
                  rw [hdecomp]
                  trans ((if M'.inc none ⟨w, hwx⟩ then χ' i none else 0) +
                    ∑ e : Erem, if M'.inc (some e) ⟨w, hwx⟩ then χ' i (some e) else 0)
                  · congr 1
                    simp only [hinc1, hinc2, hinc_none]
                    by_cases hw1 : w = y1
                    · have hw2 : w ≠ y2 := fun h => hy12 (hw1.symm.trans h)
                      rw [if_pos hw1, if_neg hw2, if_pos (Or.inl hw1), add_zero]
                    · by_cases hw2 : w = y2
                      · rw [if_neg hw1, if_pos hw2, if_pos (Or.inr hw2), zero_add]
                      · rw [if_neg hw1, if_neg hw2, if_neg (by tauto), add_zero]
                  · exact h0
              · intro e
                by_cases h : e ≠ e1 ∧ e ≠ e2
                · obtain ⟨i, hi⟩ := hχ'_cov (some ⟨e, h⟩)
                  exact ⟨i, by simpa [χ, h] using hi⟩
                · obtain ⟨i, hi⟩ := hχ'_cov none
                  exact ⟨i, by simpa [χ, h] using hi⟩
          · -- Subcase 2 ≤ A.card and 2 ≤ (univ \ A).card: contract each side to a single vertex!
            have hA2 : 2 ≤ A.card := by omega
            have hB2 : 2 ≤ (Finset.univ \ A).card := by omega
            let B : Finset V := Finset.univ \ A
            -- Contraction helper for any subset X ⊆ V with 2 ≤ X.card and 2 ≤ (univ \ X).card
            have hcontract : ∀ (X : Finset V), 2 ≤ X.card → 2 ≤ (Finset.univ \ X).card →
                (M.cutEdges X).card = 2 → e1 ∈ M.cutEdges X → e2 ∈ M.cutEdges X →
                ∃ χX : Fin 3 → {e : E // M.u e ∈ X ∨ M.v e ∈ X} → ZMod 2,
                  (∀ i : Fin 3, ∀ w : V, w ∈ X →
                    (∑ e : {e : E // M.u e ∈ X ∨ M.v e ∈ X}, if M.inc e.1 w then χX i e else 0) = 0) ∧
                  (∀ e : {e : E // M.u e ∈ X ∨ M.v e ∈ X}, ∃ i : Fin 3, χX i e ≠ 0) ∧
                  ∀ i : Fin 3,
                    (∀ (he1 : M.u e1 ∈ X ∨ M.v e1 ∈ X), χX i ⟨e1, he1⟩ = if i = 0 then 1 else 0) ∧
                    (∀ (he2 : M.u e2 ∈ X ∨ M.v e2 ∈ X), χX i ⟨e2, he2⟩ = if i = 0 then 1 else 0) := by
              intro X _ hXc2 hXcut2 he1X he2X
              have hXcut_eq : M.cutEdges X = {e1, e2} :=
                (Finset.eq_of_subset_of_card_le (by
                  intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with rfl | rfl <;> assumption) (by rw [Finset.card_pair he12]; omega)).symm
              let VX := Option {v : V // v ∈ X}
              let EX := {e : E // M.u e ∈ X ∨ M.v e ∈ X}
              let projX : V → VX := fun w => if hw : w ∈ X then some ⟨w, hw⟩ else none
              have hXc_ne : (Finset.univ \ X).Nonempty := Finset.card_pos.mp (by omega)
              have hproj_surj : Function.Surjective projX := by
                intro z
                cases z with
                | none =>
                  obtain ⟨w, hw⟩ := hXc_ne
                  exact ⟨w, by simp [projX, (Finset.mem_sdiff.mp hw).2]⟩
                | some v => exact ⟨v.1, by simp [projX, v.2]⟩
              let MX : MGraph VX EX :=
                { u := fun e => projX (M.u e.1)
                  v := fun e => projX (M.v e.1)
                  loopless := fun e h => by
                    dsimp [projX] at h
                    by_cases hu : M.u e.1 ∈ X <;> by_cases hv : M.v e.1 ∈ X
                    · rw [dif_pos hu, dif_pos hv] at h
                      exact M.loopless e.1 (congrArg Subtype.val (Option.some.inj h))
                    · simp [hu, hv] at h
                    · simp [hu, hv] at h
                    · rcases e.2 with hu' | hv'
                      · exact hu hu'
                      · exact hv hv' }
              have hVX_card : Fintype.card VX = X.card + 1 := by
                rw [Fintype.card_option, Fintype.card_coe]
              have hVX_lt : Fintype.card VX < n := by
                have hcompl_card : X.card + (Finset.univ \ X).card = n := by
                  have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) X
                  rw [Finset.univ_inter, Finset.card_univ, hcard] at this; omega
                omega
              have hMX_2ec : ∀ S : Finset VX, S.Nonempty → S ≠ Finset.univ → 2 ≤ (MX.cutEdges S).card := by
                intro S hS_ne hS_pr
                let SV : Finset V := Finset.univ.filter fun w => projX w ∈ S
                have hSV_ne : SV.Nonempty := by
                  obtain ⟨z, hz⟩ := hS_ne
                  obtain ⟨w, rfl⟩ := hproj_surj z
                  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hz⟩⟩
                have hSV_pr : SV ≠ Finset.univ := by
                  obtain ⟨z, hz⟩ : ∃ z : VX, z ∉ S := by
                    by_contra hall; push Not at hall; exact hS_pr (Finset.eq_univ_iff_forall.mpr hall)
                  obtain ⟨w, rfl⟩ := hproj_surj z
                  intro huniv
                  have hwSV : w ∈ SV := by rw [huniv]; exact Finset.mem_univ w
                  exact hz (Finset.mem_filter.mp hwSV).2
                have hcut_SV := h2ec SV hSV_ne hSV_pr
                have hsub : M.cutEdges SV ⊆ (MX.cutEdges S).image Subtype.val := by
                  intro e he
                  have hne_mem : (projX (M.u e) ∈ S) ≠ (projX (M.v e) ∈ S) := by
                    simpa [MGraph.cutEdges, SV] using (Finset.mem_filter.mp he).2
                  have hinX : M.u e ∈ X ∨ M.v e ∈ X := by
                    by_contra hnot; push Not at hnot
                    have h1 : projX (M.u e) = none := by simp [projX, hnot.1]
                    have h2 : projX (M.v e) = none := by simp [projX, hnot.2]
                    exact hne_mem (by rw [h1, h2])
                  refine Finset.mem_image.mpr ⟨⟨e, hinX⟩, ?_, rfl⟩
                  simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, MX]
                  exact hne_mem
                have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
                omega
              obtain ⟨χ0, hχ0⟩ := ih (Fintype.card VX) hVX_lt VX EX MX rfl hMX_2ec
              have he1_in : M.u e1 ∈ X ∨ M.v e1 ∈ X := by
                have h := (Finset.mem_filter.mp he1X).2
                by_contra hnot; push Not at hnot; exact h (by simp [hnot.1, hnot.2])
              have he2_in : M.u e2 ∈ X ∨ M.v e2 ∈ X := by
                have h := (Finset.mem_filter.mp he2X).2
                by_contra hnot; push Not at hnot; exact h (by simp [hnot.1, hnot.2])
              let e1X : EX := ⟨e1, he1_in⟩
              let e2X : EX := ⟨e2, he2_in⟩
              have he12X : e1X ≠ e2X := fun h => he12 (congrArg Subtype.val h)
              obtain ⟨χX, ⟨hχX_even, hχX_cov⟩, h0, h1, h2⟩ := MX.threeCover_normalize hχ0 e1X
              -- Show that none is incident ONLY to e1X and e2X in MX!
              have hinc_none : ∀ e : EX, MX.inc e none ↔ e = e1X ∨ e = e2X := by
                intro e
                have hiff1 : MX.inc e none ↔ e.1 ∈ M.cutEdges X := by
                  simp only [MGraph.inc, MX, projX, MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases e.2 with hu | hv
                  · by_cases hv' : M.v e.1 ∈ X
                    · simp [hu, hv']
                    · simp [hu, hv']
                  · by_cases hu' : M.u e.1 ∈ X
                    · simp [hu', hv]
                    · simp [hu', hv]
                rw [hiff1, hXcut_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
              have he2_eq_e1 : ∀ i : Fin 3, χX i e2X = χX i e1X := by
                intro i
                have hsum := hχX_even i none
                have hs : (∑ e : EX, if MX.inc e none then χX i e else 0) = χX i e1X + χX i e2X := by
                  rw [← Finset.sum_filter]
                  have hf : (Finset.univ.filter fun e : EX => MX.inc e none) = {e1X, e2X} := by
                    ext e; simp [hinc_none]
                  rw [hf, Finset.sum_pair he12X]
                rw [hs] at hsum
                have : χX i e1X + χX i e2X + χX i e1X = 0 + χX i e1X := by rw [hsum]
                calc χX i e2X = (χX i e1X + χX i e1X) + χX i e2X := by rw [zmod2_add_self, zero_add]
                  _ = χX i e1X + χX i e2X + χX i e1X := by ring
                  _ = χX i e1X := by rw [this, zero_add]
              refine ⟨χX, ?_, hχX_cov, ?_⟩
              · intro i w hw
                have h0w := hχX_even i (some ⟨w, hw⟩)
                have hinc_w : ∀ e : EX, MX.inc e (some ⟨w, hw⟩) ↔ M.inc e.1 w := by
                  intro e
                  simp only [MGraph.inc, MX, projX]
                  constructor
                  · rintro (h | h)
                    · by_cases hu : M.u e.1 ∈ X
                      · rw [dif_pos hu] at h
                        exact Or.inl (congrArg Subtype.val (Option.some.inj h))
                      · simp [hu] at h
                    · by_cases hv : M.v e.1 ∈ X
                      · rw [dif_pos hv] at h
                        exact Or.inr (congrArg Subtype.val (Option.some.inj h))
                      · simp [hv] at h
                  · rintro (h | h)
                    · left; simp [h, hw]
                    · right; simp [h, hw]
                simpa [hinc_w] using h0w
              · intro i
                have hval : χX i e1X = if i = 0 then 1 else 0 := by
                  by_cases hi0 : i = 0
                  · subst hi0; simpa using h0
                  · rw [if_neg hi0]
                    have hval_or : i.val = 1 ∨ i.val = 2 := by
                      have hlt := i.isLt
                      have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                      omega
                    rcases hval_or with h | h
                    · have : i = 1 := Fin.ext h; subst this; exact h1
                    · have : i = 2 := Fin.ext h; subst this; exact h2
                constructor
                · intro he1'; exact hval
                · intro he2'; rw [show (⟨e2, he2'⟩ : EX) = e2X from rfl, he2_eq_e1 i, hval]
            have he1A : e1 ∈ M.cutEdges A := by rw [hcut_eq]; simp
            have he2A : e2 ∈ M.cutEdges A := by rw [hcut_eq]; simp
            have hBcut_eq : M.cutEdges B = M.cutEdges A := M.cutEdges_compl A
            have hBc_card : (Finset.univ \ B).card = A.card := by
              have : Finset.univ \ B = A := by ext w; simp [B]
              rw [this]
            obtain ⟨χA, hA_even, hA_cov, hA_cut⟩ := hcontract A hA2 hB2 hA_cut2 he1A he2A
            obtain ⟨χB, hB_even, hB_cov, hB_cut⟩ := hcontract B hB2 (by omega)
              (by rw [hBcut_eq]; exact hA_cut2) (by rw [hBcut_eq]; exact he1A) (by rw [hBcut_eq]; exact he2A)
            let χ : Fin 3 → E → ZMod 2 := fun i e =>
              if hA : M.u e ∈ A ∨ M.v e ∈ A then χA i ⟨e, hA⟩
              else χB i ⟨e, by
                have hu : M.u e ∉ A := fun h => hA (Or.inl h)
                exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)⟩
            have hχ_eqA : ∀ i : Fin 3, ∀ e : E, ∀ hA : M.u e ∈ A ∨ M.v e ∈ A,
                χ i e = χA i ⟨e, hA⟩ := fun i e hA => by simp [χ, hA]
            have hχ_eqB : ∀ i : Fin 3, ∀ e : E, ∀ hB : M.u e ∈ B ∨ M.v e ∈ B,
                χ i e = χB i ⟨e, hB⟩ := by
              intro i e hB
              by_cases hA : M.u e ∈ A ∨ M.v e ∈ A
              · rw [hχ_eqA i e hA]
                have he_cut : e ∈ M.cutEdges A := by
                  simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases hA with huA | hvA <;> rcases hB with huB | hvB
                  · exact absurd huA (Finset.mem_sdiff.mp huB).2
                  · simp [huA, (Finset.mem_sdiff.mp hvB).2]
                  · simp [hvA, (Finset.mem_sdiff.mp huB).2]
                  · exact absurd hvA (Finset.mem_sdiff.mp hvB).2
                rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at he_cut
                rcases he_cut with rfl | rfl
                · rw [(hA_cut i).1 hA, (hB_cut i).1 hB]
                · rw [(hA_cut i).2 hA, (hB_cut i).2 hB]
              · simp [χ, hA]
            refine ⟨χ, ?_, ?_⟩
            · intro i w
              by_cases hwA : w ∈ A
              · have hsum_eq : (∑ e : E, if M.inc e w then χ i e else 0) =
                    ∑ e : {e : E // M.u e ∈ A ∨ M.v e ∈ A}, if M.inc e.1 w then χA i e else 0 := by
                  rw [← Finset.sum_filter]
                  symm
                  rw [← Finset.sum_filter]
                  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
                  · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
                  · intro a _ b _ h; exact Subtype.ext h
                  · intro e he
                    have hinc : M.inc e w := (Finset.mem_filter.mp he).2
                    have hinA : M.u e ∈ A ∨ M.v e ∈ A := by
                      rcases hinc with hu | hv
                      · exact Or.inl (hu.symm ▸ hwA)
                      · exact Or.inr (hv.symm ▸ hwA)
                    exact ⟨⟨e, hinA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
                  · intro e _; exact (hχ_eqA i e.1 e.2).symm
                rw [hsum_eq]; exact hA_even i w hwA
              · have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩
                have hsum_eq : (∑ e : E, if M.inc e w then χ i e else 0) =
                    ∑ e : {e : E // M.u e ∈ B ∨ M.v e ∈ B}, if M.inc e.1 w then χB i e else 0 := by
                  rw [← Finset.sum_filter]
                  symm
                  rw [← Finset.sum_filter]
                  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
                  · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
                  · intro a _ b _ h; exact Subtype.ext h
                  · intro e he
                    have hinc : M.inc e w := (Finset.mem_filter.mp he).2
                    have hinB : M.u e ∈ B ∨ M.v e ∈ B := by
                      rcases hinc with hu | hv
                      · exact Or.inl (hu.symm ▸ hwB)
                      · exact Or.inr (hv.symm ▸ hwB)
                    exact ⟨⟨e, hinB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
                  · intro e _; exact (hχ_eqB i e.1 e.2).symm
                rw [hsum_eq]; exact hB_even i w hwB
            · intro e
              by_cases hA : M.u e ∈ A ∨ M.v e ∈ A
              · obtain ⟨i, hi⟩ := hA_cov ⟨e, hA⟩
                exact ⟨i, by rwa [hχ_eqA i e hA]⟩
              · have hB : M.u e ∈ B ∨ M.v e ∈ B :=
                  Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hA (Or.inl h)⟩)
                obtain ⟨i, hi⟩ := hB_cov ⟨e, hB⟩
                exact ⟨i, by rwa [hχ_eqB i e hB]⟩

/- ### Part 4: Bridge from bridgeless `SimpleGraph` to 2-edge-connected multigraphs -/

lemma zmod2_natCast_eq_zero_iff_even (m : ℕ) : (m : ZMod 2) = 0 ↔ Even m := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

lemma walk_crosses_cut {V : Type} {G : SimpleGraph V} {A : Set V} {x y : V}
    (hx : x ∈ A) (hy : y ∉ A) (p : G.Walk x y) :
    ∃ a b : V, G.Adj a b ∧ a ∈ A ∧ b ∉ A ∧ s(a, b) ∈ p.edges := by
  induction p with
  | nil => exact absurd hx hy
  | @cons u v w huv q ih =>
    by_cases hv : v ∈ A
    · obtain ⟨a, b, hab, ha, hb, hmem⟩ := ih hv hy
      exact ⟨a, b, hab, ha, hb, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨u, v, huv, hx, hv, List.mem_cons_self ..⟩

theorem main_proof : OMA.R_opg_m_n_cycle_covers_R2_H2_R1.H1 := by
  intro V _ _ G hbr
  -- For each connected component K of G, construct a 2-edge-connected multigraph M_K
  let compOf : V → G.ConnectedComponent := G.connectedComponentMk
  let edgeU (e : G.edgeFinset) : V := (Quot.out e.1).1
  let edgeV (e : G.edgeFinset) : V := (Quot.out e.1).2
  have hedge_mk : ∀ e : G.edgeFinset, s(edgeU e, edgeV e) = e.1 := fun e => Quot.out_eq e.1
  have hedge_adj : ∀ e : G.edgeFinset, G.Adj (edgeU e) (edgeV e) := by
    intro e
    have hmem : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
    rw [← hedge_mk e] at hmem
    exact hmem
  have hedge_ne : ∀ e : G.edgeFinset, edgeU e ≠ edgeV e := fun e => G.ne_of_adj (hedge_adj e)
  have hedge_comp : ∀ e : G.edgeFinset, compOf (edgeU e) = compOf (edgeV e) := fun e =>
    SimpleGraph.ConnectedComponent.eq.mpr (hedge_adj e).reachable
  -- Build 3-cover on each connected component K
  have hcomp_cover : ∀ K : G.ConnectedComponent,
      ∃ χK : Fin 3 → {e : G.edgeFinset // compOf (edgeU e) = K} → ZMod 2,
        let VK := {v : V // compOf v = K}
        let EK := {e : G.edgeFinset // compOf (edgeU e) = K}
        let MK : MGraph VK EK :=
          { u := fun e => ⟨edgeU e.1, e.2⟩
            v := fun e => ⟨edgeV e.1, (hedge_comp e.1).symm.trans e.2⟩
            loopless := fun e h => hedge_ne e.1 (congrArg Subtype.val h) }
        MK.IsThreeCover χK := by
    intro K
    let VK := {v : V // compOf v = K}
    let EK := {e : G.edgeFinset // compOf (edgeU e) = K}
    let MK : MGraph VK EK :=
      { u := fun e => ⟨edgeU e.1, e.2⟩
        v := fun e => ⟨edgeV e.1, (hedge_comp e.1).symm.trans e.2⟩
        loopless := fun e h => hedge_ne e.1 (congrArg Subtype.val h) }
    apply threeCover_of_two_edge_connected (Fintype.card VK) VK EK MK rfl
    intro A hA_ne hA_pr
    obtain ⟨x, hxA⟩ := hA_ne
    obtain ⟨y, hyA⟩ : ∃ y : VK, y ∉ A := by
      by_contra hall; push Not at hall; exact hA_pr (Finset.eq_univ_iff_forall.mpr hall)
    have hreach_xy : G.Reachable x.1 y.1 :=
      SimpleGraph.ConnectedComponent.eq.mp (x.2.trans y.2.symm)
    obtain ⟨p⟩ := hreach_xy
    let AV : Set V := {w : V | ∃ hw : compOf w = K, (⟨w, hw⟩ : VK) ∈ A}
    have hxAV : x.1 ∈ AV := ⟨x.2, hxA⟩
    have hyAV : y.1 ∉ AV := fun ⟨_, hy'⟩ => hyA hy'
    obtain ⟨a1, b1, hab1, ha1, hb1, _⟩ := walk_crosses_cut hxAV hyAV p
    have ha1_comp : compOf a1 = K := ha1.1
    have hb1_comp : compOf b1 = K := (SimpleGraph.ConnectedComponent.eq.mpr hab1.reachable).symm.trans ha1_comp
    let e1_sub : G.edgeFinset := ⟨s(a1, b1), G.mem_edgeFinset.mpr hab1⟩
    have he1_comp : compOf (edgeU e1_sub) = K := by
      have hmk := hedge_mk e1_sub
      have hpair : (edgeU e1_sub = a1 ∧ edgeV e1_sub = b1) ∨ (edgeU e1_sub = b1 ∧ edgeV e1_sub = a1) :=
        Sym2.eq_iff.mp hmk
      rcases hpair with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hu ▸ ha1_comp
      · exact hu ▸ hb1_comp
    let e1K : EK := ⟨e1_sub, he1_comp⟩
    have he1_cut : e1K ∈ MK.cutEdges A := by
      simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, MK]
      have hpair : (edgeU e1_sub = a1 ∧ edgeV e1_sub = b1) ∨ (edgeU e1_sub = b1 ∧ edgeV e1_sub = a1) :=
        Sym2.eq_iff.mp (hedge_mk e1_sub)
      have ha1_in : (⟨a1, ha1_comp⟩ : VK) ∈ A := ha1.2
      have hb1_out : (⟨b1, hb1_comp⟩ : VK) ∉ A := fun h => hb1 ⟨hb1_comp, h⟩
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have h1 : (⟨edgeU e1_sub, he1_comp⟩ : VK) = ⟨a1, ha1_comp⟩ := Subtype.ext hu
        have h2 : (⟨edgeV e1_sub, (hedge_comp e1_sub).symm.trans he1_comp⟩ : VK) = ⟨b1, hb1_comp⟩ := Subtype.ext hv
        rw [h1, h2]; simp [ha1_in, hb1_out]
      · have h1 : (⟨edgeU e1_sub, he1_comp⟩ : VK) = ⟨b1, hb1_comp⟩ := Subtype.ext hu
        have h2 : (⟨edgeV e1_sub, (hedge_comp e1_sub).symm.trans he1_comp⟩ : VK) = ⟨a1, ha1_comp⟩ := Subtype.ext hv
        rw [h1, h2]; simp [ha1_in, hb1_out]
    -- Since s(a1, b1) is NOT a bridge, there is a walk in G.deleteEdges {s(a1, b1)} from a1 to b1!
    have hnb : ¬ G.IsBridge s(a1, b1) := hbr s(a1, b1) hab1
    rw [SimpleGraph.isBridge_iff] at hnb
    have hreach_del : (G.deleteEdges {s(a1, b1)}).Reachable a1 b1 := by
      by_contra hnr; exact hnb hnr
    obtain ⟨q⟩ := hreach_del
    obtain ⟨a2, b2, hab2_del, ha2, hb2, _⟩ := walk_crosses_cut ha1 hb1 q
    have hab2 : G.Adj a2 b2 := (SimpleGraph.deleteEdges_adj.mp hab2_del).1
    have hne12_edge : s(a2, b2) ≠ s(a1, b1) := by
      have hnot := (SimpleGraph.deleteEdges_adj.mp hab2_del).2
      simpa using hnot
    have ha2_comp : compOf a2 = K := ha2.1
    have hb2_comp : compOf b2 = K := (SimpleGraph.ConnectedComponent.eq.mpr hab2.reachable).symm.trans ha2_comp
    let e2_sub : G.edgeFinset := ⟨s(a2, b2), G.mem_edgeFinset.mpr hab2⟩
    have he2_comp : compOf (edgeU e2_sub) = K := by
      have hpair : (edgeU e2_sub = a2 ∧ edgeV e2_sub = b2) ∨ (edgeU e2_sub = b2 ∧ edgeV e2_sub = a2) :=
        Sym2.eq_iff.mp (hedge_mk e2_sub)
      rcases hpair with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hu ▸ ha2_comp
      · exact hu ▸ hb2_comp
    let e2K : EK := ⟨e2_sub, he2_comp⟩
    have he2_cut : e2K ∈ MK.cutEdges A := by
      simp only [MGraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, MK]
      have hpair : (edgeU e2_sub = a2 ∧ edgeV e2_sub = b2) ∨ (edgeU e2_sub = b2 ∧ edgeV e2_sub = a2) :=
        Sym2.eq_iff.mp (hedge_mk e2_sub)
      have ha2_in : (⟨a2, ha2_comp⟩ : VK) ∈ A := ha2.2
      have hb2_out : (⟨b2, hb2_comp⟩ : VK) ∉ A := fun h => hb2 ⟨hb2_comp, h⟩
      rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have h1 : (⟨edgeU e2_sub, he2_comp⟩ : VK) = ⟨a2, ha2_comp⟩ := Subtype.ext hu
        have h2 : (⟨edgeV e2_sub, (hedge_comp e2_sub).symm.trans he2_comp⟩ : VK) = ⟨b2, hb2_comp⟩ := Subtype.ext hv
        rw [h1, h2]; simp [ha2_in, hb2_out]
      · have h1 : (⟨edgeU e2_sub, he2_comp⟩ : VK) = ⟨b2, hb2_comp⟩ := Subtype.ext hu
        have h2 : (⟨edgeV e2_sub, (hedge_comp e2_sub).symm.trans he2_comp⟩ : VK) = ⟨a2, ha2_comp⟩ := Subtype.ext hv
        rw [h1, h2]; simp [ha2_in, hb2_out]
    have he12K : e1K ≠ e2K := fun h =>
      hne12_edge (congrArg Subtype.val (congrArg Subtype.val h)).symm
    have hsub_pair : ({e1K, e2K} : Finset EK) ⊆ MK.cutEdges A := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc 2 = ({e1K, e2K} : Finset EK).card := (Finset.card_pair he12K).symm
      _ ≤ (MK.cutEdges A).card := Finset.card_le_card hsub_pair
  choose χK hχK using hcomp_cover
  have hχK_eq : ∀ {K1 K2 : G.ConnectedComponent} (hK : K1 = K2) (i : Fin 3) (e : G.edgeFinset)
      (h1 : compOf (edgeU e) = K1),
      χK K1 i ⟨e, h1⟩ = χK K2 i ⟨e, h1.trans hK⟩ := by
    intro K1 K2 hK; subst hK; intro i e h1; rfl
  let C : Fin 3 → Finset (Sym2 V) := fun i =>
    (Finset.univ.filter fun e : G.edgeFinset => χK (compOf (edgeU e)) i ⟨e, rfl⟩ ≠ 0).image Subtype.val
  refine ⟨C, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Finset.mem_image] at he
      obtain ⟨e', _, rfl⟩ := he
      exact G.mem_edgeFinset.mp e'.2
    · intro x
      let K := compOf x
      let EK := {e : G.edgeFinset // compOf (edgeU e) = K}
      let active := Finset.univ.filter fun e : EK =>
        (edgeU e.1 = x ∨ edgeV e.1 = x) ∧ χK K i e ≠ 0
      -- Bijection between {w : V | s(x, w) ∈ C i} and active!
      have hcard_eq : (Finset.univ.filter fun w : V => s(x, w) ∈ C i).card = active.card := by
        symm
        refine Finset.card_bij (fun e _ => if edgeU e.1 = x then edgeV e.1 else edgeU e.1) ?_ ?_ ?_
        · intro e he
          have he' := (Finset.mem_filter.mp he).2
          have hmemC : e.1.1 ∈ C i := by
            refine Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rw [hχK_eq e.2 i e.1 rfl]
            exact he'.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hpair_eq : s(x, if edgeU e.1 = x then edgeV e.1 else edgeU e.1) = e.1.1 := by
            split_ifs with hu
            · rw [← hu, hedge_mk]
            · rcases he'.1 with hu' | hv'
              · exact absurd hu' hu
              · rw [← hv', Sym2.eq_swap, hedge_mk]
          rwa [hpair_eq]
        · intro e1 he1 e2 he2 hval
          have he1' := (Finset.mem_filter.mp he1).2.1
          have he2' := (Finset.mem_filter.mp he2).2.1
          have hs1 : s(x, if edgeU e1.1 = x then edgeV e1.1 else edgeU e1.1) = e1.1.1 := by
            split_ifs with hu
            · rw [← hu, hedge_mk]
            · rcases he1' with hu' | hv'
              · exact absurd hu' hu
              · rw [← hv', Sym2.eq_swap, hedge_mk]
          have hs2 : s(x, if edgeU e2.1 = x then edgeV e2.1 else edgeU e2.1) = e2.1.1 := by
            split_ifs with hu
            · rw [← hu, hedge_mk]
            · rcases he2' with hu' | hv'
              · exact absurd hu' hu
              · rw [← hv', Sym2.eq_swap, hedge_mk]
          apply Subtype.ext; apply Subtype.ext
          rw [← hs1, ← hs2, hval]
        · intro w hw
          have hwC : s(x, w) ∈ C i := (Finset.mem_filter.mp hw).2
          rw [Finset.mem_image] at hwC
          obtain ⟨e, he_filt, hse⟩ := hwC
          have hnz := (Finset.mem_filter.mp he_filt).2
          have hpair : (edgeU e = x ∧ edgeV e = w) ∨ (edgeU e = w ∧ edgeV e = x) :=
            Sym2.eq_iff.mp ((hedge_mk e).trans hse)
          have he_comp : compOf (edgeU e) = K := by
            rcases hpair with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact hu ▸ rfl
            · exact (hedge_comp e).trans (hv ▸ rfl)
          refine ⟨⟨e, he_comp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rcases hpair with ⟨hu, _⟩ | ⟨_, hv⟩
            · exact Or.inl hu
            · exact Or.inr hv
          · rw [← hχK_eq he_comp i e rfl]; exact hnz
          · rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · simp [hu, hv]
            · have hne : edgeU e ≠ x := fun h => hedge_ne e (h.trans hv.symm)
              rw [if_neg hne, hu]
      rw [hcard_eq, ← zmod2_natCast_eq_zero_iff_even]
      have hcast : (active.card : ZMod 2) =
          ∑ e : EK, if (edgeU e.1 = x ∨ edgeV e.1 = x) then χK K i e else 0 := by
        have h1 : (active.card : ZMod 2) = ∑ e : EK, if e ∈ active then (1 : ZMod 2) else 0 := by
          have hf : (Finset.univ.filter fun e : EK => e ∈ active) = active := by ext e; simp
          rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [h1]
        apply Finset.sum_congr rfl; intro e _
        by_cases hinc : edgeU e.1 = x ∨ edgeV e.1 = x
        · by_cases hnz : χK K i e = 0
          · simp [active, hinc, hnz]
          · simp [active, hinc, zmod2_eq_one_of_ne_zero hnz]
        · simp [active, hinc]
      rw [hcast]
      have h0 := (hχK K).1 i ⟨x, rfl⟩
      simpa [MGraph.inc, Subtype.mk.injEq] using h0
  · intro e he
    let ef : G.edgeFinset := ⟨e, G.mem_edgeFinset.mpr he⟩
    obtain ⟨i, hi⟩ := (hχK (compOf (edgeU ef))).2 ⟨ef, rfl⟩
    refine ⟨i, Finset.mem_image.mpr ⟨ef, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩

end OMA.P_opg_m_n_cycle_covers_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_m_n_cycle_covers_R2_H2_R1.H1 :=
  OMA.P_opg_m_n_cycle_covers_R2_H2_R1_H1.main_proof

