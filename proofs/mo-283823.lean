import OMAStatements.S_mo_283823

open OMA.S_mo_283823

namespace OMA.P283823

universe u v

lemma fin_adjoin {U : Type u} {G : Set (Set U)} {T : Set U} (h : GroundLike G T)
    {W₁ W₂ : Set U} (h₁ : W₁ ∈ G) (h₂ : W₂ ∈ G) (S : Set U) (hS : S.Finite) :
    S ⊆ W₁ ∩ W₂ → S ⊆ T → ∃ N ∈ G, N ⊆ W₁ ∧ N ⊆ W₂ ∧ S ⊆ N := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro _ _
    obtain ⟨W, hW, h3, h4⟩ := h.directed W₁ h₁ W₂ h₂
    exact ⟨W, hW, h3, h4, Set.empty_subset _⟩
  | @insert y S hy hS ih =>
    intro h3 h4
    obtain ⟨N, hN, h5, h6, h7⟩ := ih (fun x hx => h3 (Set.mem_insert_of_mem _ hx))
      (fun x hx => h4 (Set.mem_insert_of_mem _ hx))
    obtain ⟨M, hM, h8, h9, h10⟩ := h.adjoin N hN y (h4 (Set.mem_insert _ _))
    have h11 := h3 (Set.mem_insert y S)
    refine ⟨M, hM, h10 _ h₁ h5 h11.1, h10 _ h₂ h6 h11.2, ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | hx
    · exact h9
    · exact h8 (h7 hx)

lemma part_one {U : Type u} {G : Set (Set U)} {T : Set U} (h : GroundLike G T)
    {X : Type v} {A : Set (Set X)} {Y : Set U} {f : X ≃ Y} (hf : Represents G Y f A)
    {a b : Set X} (ha : a ∈ A) (hb : b ∈ A) {S : Set X} (hS : S.Finite) (hSab : S ⊆ a ∩ b)
    (hST : ∀ x ∈ S, (f x : U) ∈ T) : ∃ c ∈ A, S ⊆ c ∧ c ⊆ a ∩ b := by
  obtain ⟨W₁, h₁, e₁⟩ := (hf a).1 ha
  obtain ⟨W₂, h₂, e₂⟩ := (hf b).1 hb
  have key : ∀ {c : Set X} {W : Set U}, Y ∩ W = (fun x => (f x : U)) '' c →
      ∀ x, x ∈ c ↔ (f x : U) ∈ W := by
    intro c W e x
    constructor
    · intro hx
      have : (f x : U) ∈ Y ∩ W := by rw [e]; exact ⟨x, hx, rfl⟩
      exact this.2
    · intro hx
      have : (f x : U) ∈ (fun x => (f x : U)) '' c := by rw [← e]; exact ⟨(f x).2, hx⟩
      obtain ⟨z, hz, hzx⟩ := this
      have : z = x := f.injective (Subtype.ext hzx)
      exact this ▸ hz
  obtain ⟨N, hN, h3, h4, h5⟩ := fin_adjoin h h₁ h₂ ((fun x => (f x : U)) '' S) (hS.image _)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(key e₁ x).1 (hSab hx).1, (key e₂ x).1 (hSab hx).2⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact hST x hx)
  have e : Y ∩ N = (fun x => (f x : U)) '' {x | (f x : U) ∈ N} := by
    ext y
    constructor
    · rintro ⟨hy, hyN⟩
      refine ⟨f.symm ⟨y, hy⟩, ?_, ?_⟩
      · show ((f (f.symm ⟨y, hy⟩) : Y) : U) ∈ N
        rw [Equiv.apply_symm_apply]; exact hyN
      · show ((f (f.symm ⟨y, hy⟩) : Y) : U) = y
        rw [Equiv.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(f x).2, hx⟩
  refine ⟨{x | (f x : U) ∈ N}, (hf _).2 ⟨N, hN, e⟩, fun x hx => h5 ⟨x, hx, rfl⟩, fun x hx => ?_⟩
  exact ⟨(key e₁ x).2 (h3 hx), (key e₂ x).2 (h4 hx)⟩

lemma bad_admissible : Admissible Bad := by
  have hu : (Set.univ : Set (Fin 3)) ∈ Bad := by simp [Bad]
  have he : (∅ : Set (Fin 3)) ∈ Bad := by simp [Bad]
  refine ⟨hu, ?_, ∅, he, fun a _ => Set.empty_subset _⟩
  have triv1 : ∀ a ∈ Bad, ∀ b ∈ Bad, a ⊆ b →
      ∃ c ∈ Bad, a ⊆ c ∧ b ⊆ c ∧ ∀ d ∈ Bad, a ⊆ d → b ⊆ d → c ⊆ d :=
    fun a _ b hb hab => ⟨b, hb, hab, subset_rfl, fun d _ _ h => h⟩
  have triv2 : ∀ a ∈ Bad, ∀ b ∈ Bad, b ⊆ a →
      ∃ c ∈ Bad, a ⊆ c ∧ b ⊆ c ∧ ∀ d ∈ Bad, a ⊆ d → b ⊆ d → c ⊆ d :=
    fun a ha b _ hab => ⟨a, ha, subset_rfl, hab, fun d _ h _ => h⟩
  have cov : ∀ d : Set (Fin 3), ({0, 1} : Set (Fin 3)) ⊆ d → ({0, 2} : Set (Fin 3)) ⊆ d →
      Set.univ ⊆ d := by
    intro d h1 h2 x _
    fin_cases x
    · exact h1 (by simp)
    · exact h1 (by simp)
    · exact h2 (by simp)
  intro a ha b hb
  have ha' := ha
  have hb' := hb
  simp only [Bad, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl
  · exact triv1 _ ha' _ hb' (Set.empty_subset _)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact triv2 _ ha' _ hb' (Set.empty_subset _)
    · exact triv1 _ ha' _ hb' subset_rfl
    · exact ⟨_, hu, Set.subset_univ _, Set.subset_univ _, fun d _ h1 h2 => cov d h1 h2⟩
    · exact triv1 _ ha' _ hb' (Set.subset_univ _)
  · rcases hb with rfl | rfl | rfl | rfl
    · exact triv2 _ ha' _ hb' (Set.empty_subset _)
    · exact ⟨_, hu, Set.subset_univ _, Set.subset_univ _, fun d _ h1 h2 => cov d h2 h1⟩
    · exact triv1 _ ha' _ hb' subset_rfl
    · exact triv1 _ ha' _ hb' (Set.subset_univ _)
  · exact triv2 _ ha' _ hb' (Set.subset_univ _)

lemma part_two {U : Type u} {G : Set (Set U)} {T : Set U} (h : GroundLike G T)
    {Y : Set U} {f : Fin 3 ≃ Y} (hf : Represents G Y f Bad) : (f 0 : U) ∉ T := by
  intro h0
  obtain ⟨c, hc, h1, h2⟩ := part_one h hf (a := {0, 1}) (b := {0, 2}) (by simp [Bad])
    (by simp [Bad]) (S := {0}) (Set.finite_singleton _)
    (by rintro x rfl; simp) (by rintro x rfl; exact h0)
  have h3 : (0 : Fin 3) ∈ c := h1 rfl
  have h4 : (1 : Fin 3) ∉ c := fun h => by simpa using (h2 h).2
  have h5 : (2 : Fin 3) ∉ c := fun h => by simpa using (h2 h).1
  simp only [Bad, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact h3
  · exact h4 (by simp)
  · exact h5 (by simp)
  · exact h4 trivial

lemma part_three {X : Type v} [Finite X] {A : Set (Set X)} (hu : Set.univ ∈ A)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ∩ b ∈ A) :
    ∃ (U : Type v) (G : Set (Set U)) (T : Set U), GroundLike G T ∧
      ∃ (Y : Set U) (f : X ≃ Y), Y ⊆ T ∧ Represents G Y f A := by
  refine ⟨X, A, Set.univ, ⟨hu, fun a ha b hb => ⟨a ∩ b, hA a ha b hb, Set.inter_subset_left,
    Set.inter_subset_right⟩, ?_⟩, Set.univ, (Equiv.Set.univ X).symm, subset_rfl, ?_⟩
  · intro W hW y _
    obtain ⟨N, hN⟩ := (Set.toFinite {c : Set X | c ∈ A ∧ W ⊆ c ∧ y ∈ c}).exists_minimal
      ⟨Set.univ, hu, Set.subset_univ _, trivial⟩
    refine ⟨N, hN.1.1, hN.1.2.1, hN.1.2.2, fun W' hW' h1 h2 => ?_⟩
    have h3 : N ⊆ N ∩ W' := hN.2 ⟨hA _ hN.1.1 _ hW', Set.subset_inter hN.1.2.1 h1, hN.1.2.2, h2⟩
      Set.inter_subset_left
    exact fun x hx => (h3 hx).2
  · intro a
    have e : (fun x => (((Equiv.Set.univ X).symm x : (Set.univ : Set X)) : X)) '' a = a := by
      have : (fun x => (((Equiv.Set.univ X).symm x : (Set.univ : Set X)) : X)) = id := by
        funext x; rfl
      rw [this, Set.image_id]
    constructor
    · intro ha
      exact ⟨a, ha, by rw [e, Set.univ_inter]⟩
    · rintro ⟨W, hW, h⟩
      rw [e, Set.univ_inter] at h
      exact h ▸ hW

end OMA.P283823

open OMA.P283823

theorem OMA.solution : type_of% @OMA.S_mo_283823.main := by
  refine ⟨fun U G T h X A Y f hf a ha b hb S hS h1 h2 => part_one h hf ha hb hS h1 h2,
    ⟨bad_admissible, fun U G T h Y f hf => part_two h hf⟩, fun X _ A hu => ⟨part_three hu, ?_⟩⟩
  rintro ⟨U, G, T, h, Y, f, hY, hf⟩ a ha b hb
  obtain ⟨c, hc, h1, h2⟩ := part_one h hf ha hb (Set.toFinite (a ∩ b)) subset_rfl
    (fun x _ => hY (f x).2)
  rwa [Set.Subset.antisymm h1 h2]
