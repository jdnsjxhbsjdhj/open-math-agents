import OMAStatements.S_mo_474516
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of mo-474516 to countable groups with finitely generated cyclic invariants

This reduction splits `mo-474516` into three independent statements:
- `H1`: The finiteness hypothesis on `H₁(G; M)` for finitely generated `ℤ[G]`-modules `M`
  passes to every subgroup `S ≤ G` (Shapiro lemma).
- `H2`: The finiteness hypothesis on `H₁(G; M)` implies both that every cyclic
  `ℤ[G]`-module `ℤ[G] ⧸ K` has finitely generated `G`-invariants as a `ℤ`-module, and
  that `Abelianization G` is finitely generated.
- `H3`: Purely algebraic countable core without category theory or group homology.
-/

namespace OMA.R_mo_474516_R1

/-- H1: The `H₁` finiteness hypothesis passes to every subgroup. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G],
    (∀ (V : Type) [AddCommGroup V] (ρ : Representation ℤ G V),
      Module.Finite (MonoidAlgebra ℤ G) ρ.asModule →
      Module.Finite ℤ (groupHomology (Rep.of ρ) 1)) →
    ∀ (S : Subgroup G) (V : Type) [AddCommGroup V] (ρ : Representation ℤ S V),
      Module.Finite (MonoidAlgebra ℤ S) ρ.asModule →
      Module.Finite ℤ (groupHomology (Rep.of ρ) 1)

/-- H2: The `H₁` finiteness hypothesis implies finitely generated cyclic invariants and
finitely generated abelianization. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G],
    (∀ (V : Type) [AddCommGroup V] (ρ : Representation ℤ G V),
      Module.Finite (MonoidAlgebra ℤ G) ρ.asModule →
      Module.Finite ℤ (groupHomology (Rep.of ρ) 1)) →
    (∀ K : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G ⧸ K),
        (∀ x ∈ s, ∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) ∧
        ∀ x : MonoidAlgebra ℤ G ⧸ K,
          (∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) →
          x ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G ⧸ K))) ∧
    Group.FG (Abelianization G)

/-- H3: Countable algebraic core without `Rep` or `groupHomology`. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Countable G],
    (∀ K : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G ⧸ K),
        (∀ x ∈ s, ∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) ∧
        ∀ x : MonoidAlgebra ℤ G ⧸ K,
          (∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) →
          x ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G ⧸ K))) →
    (∀ S : Subgroup G, Group.FG (Abelianization S)) →
    Group.FG G

private lemma exists_not_mem_closure_finset {G : Type} [Group G]
    (hnot : ¬ Group.FG G) (s : Finset G) :
    ∃ x : G, x ∉ Subgroup.closure (s : Set G) := by
  by_contra h
  push Not at h
  apply hnot
  refine ⟨s, ?_⟩
  ext x
  simp [h x]

private lemma countable_subgroup_closure_of_countable {G : Type} [Group G]
    {A : Set G} (hA : A.Countable) : Countable (Subgroup.closure A) := by
  have : Countable A := hA.to_subtype
  have hsurj : Function.Surjective
      (FreeGroup.lift (fun a : A => (⟨a.1, Subgroup.subset_closure a.2⟩ : Subgroup.closure A))) := by
    rintro ⟨y, hy⟩
    induction hy using Subgroup.closure_induction with
    | mem a ha =>
      exact ⟨FreeGroup.of ⟨a, ha⟩, by simp⟩
    | one =>
      exact ⟨1, rfl⟩
    | mul a b ha hb iha ihb =>
      rcases iha with ⟨u, hu⟩
      rcases ihb with ⟨v, hv⟩
      exact ⟨u * v, by simp [hu, hv]⟩
    | inv a ha iha =>
      rcases iha with ⟨u, hu⟩
      exact ⟨u⁻¹, by simp [hu]; rfl⟩
  exact hsurj.countable

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_474516.main := by
  intro h1 h2 h3 G _ hG
  classical
  by_contra hnot
  let step : Finset G → Finset G := fun s =>
    insert (Classical.choose (exists_not_mem_closure_finset hnot s)) s
  let F : ℕ → Finset G := fun n => Nat.rec ∅ (fun _ s => step s) n
  have hF_mono : ∀ n, F n ⊆ F (n + 1) := fun n => Finset.subset_insert _ _
  have hF_mono_le : ∀ {m n}, m ≤ n → F m ⊆ F n := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hF_mono _)
  have hF_strict : ∀ n, ∃ x ∈ F (n + 1), x ∉ Subgroup.closure (SetLike.coe (F n)) := by
    intro n
    exact ⟨Classical.choose (exists_not_mem_closure_finset hnot (F n)),
      Finset.mem_insert_self _ _,
      Classical.choose_spec (exists_not_mem_closure_finset hnot (F n))⟩
  let S : Subgroup G := Subgroup.closure (⋃ n : ℕ, SetLike.coe (F n))
  have hS_eq_iUnion : (S : Set G) = ⋃ n : ℕ, (Subgroup.closure (SetLike.coe (F n)) : Set G) := by
    apply Set.Subset.antisymm
    · let U : Subgroup G := {
        carrier := ⋃ n : ℕ, (Subgroup.closure (SetLike.coe (F n)) : Set G)
        mul_mem' := by
          rintro a b ha hb
          rw [Set.mem_iUnion] at ha hb ⊢
          rcases ha with ⟨m, hm⟩
          rcases hb with ⟨n, hn⟩
          refine ⟨max m n, Subgroup.mul_mem _ ?_ ?_⟩
          · exact Subgroup.closure_mono (Finset.coe_subset.mpr (hF_mono_le (le_max_left m n))) hm
          · exact Subgroup.closure_mono (Finset.coe_subset.mpr (hF_mono_le (le_max_right m n))) hn
        one_mem' := Set.mem_iUnion.mpr ⟨0, Subgroup.one_mem _⟩
        inv_mem' := by
          rintro a ha
          rw [Set.mem_iUnion] at ha ⊢
          rcases ha with ⟨m, hm⟩
          exact ⟨m, Subgroup.inv_mem _ hm⟩
      }
      change (S : Set G) ≤ (U : Set G)
      rw [show S = Subgroup.closure (⋃ n : ℕ, SetLike.coe (F n)) from rfl]
      exact (Subgroup.closure_le U).mpr (Set.iUnion_subset fun n x hx =>
        Set.mem_iUnion.mpr ⟨n, Subgroup.subset_closure hx⟩)
    · exact Set.iUnion_subset fun n =>
        Subgroup.closure_mono (Set.subset_iUnion (fun k => SetLike.coe (F k)) n)
  have hS_count : Countable S :=
    countable_subgroup_closure_of_countable (Set.countable_iUnion fun n => (F n).countable_toSet)
  have hS_fin := h1 G hG S
  have hS_cyc := (h2 S hS_fin).1
  have hS_ab : ∀ T : Subgroup S, Group.FG (Abelianization T) :=
    fun T => (h2 T (h1 S hS_fin T)).2
  have hS_fg : Group.FG S := h3 S hS_cyc hS_ab
  rcases hS_fg with ⟨T, hT⟩
  have hmem : ∀ t : S, ∃ n : ℕ, (t : G) ∈ Subgroup.closure (SetLike.coe (F n)) := by
    intro t
    have ht : (t : G) ∈ (S : Set G) := t.2
    rw [hS_eq_iUnion, Set.mem_iUnion] at ht
    exact ht
  choose idx hidx using hmem
  let N : ℕ := T.sup idx
  have hT_sub : (T : Set S).image Subtype.val ⊆ (Subgroup.closure (SetLike.coe (F N)) : Set G) := by
    rintro _ ⟨t, ht, rfl⟩
    exact Subgroup.closure_mono
      (Finset.coe_subset.mpr (hF_mono_le (Finset.le_sup (f := idx) ht))) (hidx t)
  have hS_le : S ≤ Subgroup.closure (SetLike.coe (F N)) := by
    intro x hx
    have hxT : (⟨x, hx⟩ : S) ∈ Subgroup.closure (T : Set S) := by rw [hT]; trivial
    have hmap : Subgroup.map S.subtype (Subgroup.closure (T : Set S)) ≤
        Subgroup.closure (SetLike.coe (F N)) := by
      rw [MonoidHom.map_closure]
      exact (Subgroup.closure_le _).mpr hT_sub
    exact hmap ⟨⟨x, hx⟩, hxT, rfl⟩
  rcases hF_strict N with ⟨x, hxF, hxnot⟩
  have hxS : x ∈ S := Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨N + 1, hxF⟩)
  exact hxnot (hS_le hxS)

end OMA.R_mo_474516_R1
