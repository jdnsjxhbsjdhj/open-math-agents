import OMAStatements.S_mo_306597

namespace OMA.S_mo_306597

open CategoryTheory

universe u1 v1

/-- A morphism lying in both the inverse and the direct class is an identity. -/
theorem aux_both {C : Type u1} [Category.{v1} C] (R : ReedyStructure C)
    {x y : C} {f : x ⟶ y} (hi : R.inv f) (hd : R.dir f) :
    ∃ h : x = y, HEq f (𝟙 x) :=
  R.dir_deg_eq_id hd (le_antisymm (R.dir_deg_le hd) (R.inv_deg_le hi))

/-- A split monomorphism is direct. -/
theorem aux_splitMono_dir {C : Type u1} [Category.{v1} C] (R : ReedyStructure C)
    {x y : C} (f : x ⟶ y) (g : y ⟶ x) (hfg : f ≫ g = 𝟙 x) : R.dir f := by
  obtain ⟨z, m, d, hm, hd, hmd⟩ := R.factor_exists f
  obtain ⟨w, m2, d2, hm2, hd2, hmd2⟩ := R.factor_exists (d ≫ g)
  have key : (m ≫ m2) ≫ d2 = 𝟙 x ≫ 𝟙 x := by
    rw [Category.assoc, hmd2, ← Category.assoc, hmd, hfg, Category.id_comp]
  obtain ⟨hw, -, -⟩ :=
    R.factor_unique (R.inv_comp hm hm2) hd2 (R.inv_id x) (R.dir_id x) key
  subst hw
  obtain ⟨hz, hmid⟩ :=
    R.inv_deg_eq_id hm (le_antisymm (R.inv_deg_le hm) (R.inv_deg_le hm2))
  subst hz
  have hm1 := eq_of_heq hmid
  subst hm1
  rw [← hmd, Category.id_comp]
  exact hd

/-- A split epimorphism is inverse. -/
theorem aux_splitEpi_inv {C : Type u1} [Category.{v1} C] (R : ReedyStructure C)
    {x y : C} (f : x ⟶ y) (g : y ⟶ x) (hgf : g ≫ f = 𝟙 y) : R.inv f := by
  obtain ⟨z, m, d, hm, hd, hmd⟩ := R.factor_exists f
  obtain ⟨w, m3, d3, hm3, hd3, hmd3⟩ := R.factor_exists (g ≫ m)
  have key : m3 ≫ (d3 ≫ d) = 𝟙 y ≫ 𝟙 y := by
    rw [← Category.assoc, hmd3, Category.assoc, hmd, hgf, Category.id_comp]
  obtain ⟨hw, -, -⟩ :=
    R.factor_unique hm3 (R.dir_comp hd3 hd) (R.inv_id y) (R.dir_id y) key
  subst hw
  obtain ⟨hz, hdid⟩ :=
    R.dir_deg_eq_id hd (le_antisymm (R.dir_deg_le hd) (R.dir_deg_le hd3))
  subst hz
  have hd1 := eq_of_heq hdid
  subst hd1
  rw [← hmd, Category.comp_id]
  exact hm

/-- Every isomorphism is an identity. -/
theorem aux_iso {C : Type u1} [Category.{v1} C] (R : ReedyStructure C)
    {x y : C} (e : x ≅ y) : ∃ h : x = y, HEq e.hom (𝟙 x) :=
  aux_both R (aux_splitEpi_inv R e.hom e.inv e.inv_hom_id)
    (aux_splitMono_dir R e.hom e.inv e.hom_inv_id)

/-- Unique diagonal lifting for squares with an inverse left map and a direct right map. -/
theorem aux_lift {C : Type u1} [Category.{v1} C] (R : ReedyStructure C)
    {a b c d : C} {l : a ⟶ b} {r : c ⟶ d} {u : a ⟶ c} {v : b ⟶ d}
    (hl : R.inv l) (hr : R.dir r) (hsq : l ≫ v = u ≫ r) :
    ∃! t : b ⟶ c, l ≫ t = u ∧ t ≫ r = v := by
  obtain ⟨z, m, e, hm, he, hme⟩ := R.factor_exists u
  obtain ⟨z', m', e', hm', he', hme'⟩ := R.factor_exists v
  have key : (l ≫ m') ≫ e' = m ≫ (e ≫ r) := by
    rw [Category.assoc, hme', hsq, ← hme, Category.assoc]
  obtain ⟨hz, h1, h2⟩ :=
    R.factor_unique (R.inv_comp hl hm') he' hm (R.dir_comp he hr) key
  subst hz
  have h1' := eq_of_heq h1
  have h2' := eq_of_heq h2
  refine ⟨m' ≫ e, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, h1', hme]
  · rw [Category.assoc, ← h2', hme']
  · rintro t ⟨ht1, ht2⟩
    obtain ⟨y, n, k, hn, hk, hnk⟩ := R.factor_exists t
    have e1 : (l ≫ n) ≫ k = m ≫ e := by
      rw [Category.assoc, hnk, ht1, hme]
    have e2 : n ≫ (k ≫ r) = m' ≫ e' := by
      rw [← Category.assoc, hnk, ht2, hme']
    obtain ⟨hy, -, hk'⟩ := R.factor_unique (R.inv_comp hl hn) hk hm he e1
    subst hy
    obtain ⟨-, hn', -⟩ := R.factor_unique hn (R.dir_comp hk hr) hm' he' e2
    have hk2 := eq_of_heq hk'
    have hn2 := eq_of_heq hn'
    rw [← hnk, hk2, hn2]

/-- The delooping of a group admits a classical Reedy structure iff the group is trivial. -/
theorem aux_group (G : Type v1) [Group G] :
    Nonempty (ReedyStructure (SingleObj G)) ↔ Subsingleton G := by
  constructor
  · rintro ⟨R⟩
    have hall : ∀ g : G, g = 1 := by
      intro g
      obtain ⟨_, hg⟩ := aux_iso R (x := SingleObj.star G) (y := SingleObj.star G)
        { hom := g, inv := g⁻¹, hom_inv_id := inv_mul_cancel g,
          inv_hom_id := mul_inv_cancel g }
      exact eq_of_heq hg
    exact ⟨fun a b => by rw [hall a, hall b]⟩
  · intro hG
    refine ⟨{ deg := fun _ => 0
              dir := fun _ => True
              inv := fun _ => True
              dir_id := fun _ => trivial
              inv_id := fun _ => trivial
              dir_comp := fun _ _ => trivial
              inv_comp := fun _ _ => trivial
              dir_deg_le := fun _ => le_rfl
              inv_deg_le := fun _ => le_rfl
              dir_deg_eq_id := ?_
              inv_deg_eq_id := ?_
              factor_exists := ?_
              factor_unique := ?_ }⟩
    · intro x y f _ _
      obtain rfl : x = y := Subsingleton.elim x y
      exact ⟨rfl, heq_of_eq (Subsingleton.elim (α := G) f (𝟙 x))⟩
    · intro x y f _ _
      obtain rfl : x = y := Subsingleton.elim x y
      exact ⟨rfl, heq_of_eq (Subsingleton.elim (α := G) f (𝟙 x))⟩
    · intro x y f
      exact ⟨x, 𝟙 x, f, trivial, trivial, Category.id_comp f⟩
    · intro x y z₁ z₂ m₁ e₁ m₂ e₂ _ _ _ _ _
      obtain rfl : z₁ = z₂ := Subsingleton.elim z₁ z₂
      exact ⟨rfl, heq_of_eq (Subsingleton.elim (α := G) m₁ m₂),
        heq_of_eq (Subsingleton.elim (α := G) e₁ e₂)⟩

end OMA.S_mo_306597

theorem OMA.solution : type_of% @OMA.S_mo_306597.main := by
  refine ⟨?_, ?_⟩
  · intro C _ R
    exact ⟨fun hi hd => OMA.S_mo_306597.aux_both R hi hd,
      fun e => OMA.S_mo_306597.aux_iso R e,
      fun hl hr hsq => OMA.S_mo_306597.aux_lift R hl hr hsq⟩
  · intro G _
    exact OMA.S_mo_306597.aux_group G
