import OMAStatements.S_mo_208647
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_208647

theorem countable_mem {X : Type} (I : SigmaIdeal X) (h : ∀ x : X, ({x} : Set X) ∈ I.carrier)
    (s : Set X) (hs : s.Countable) : s ∈ I.carrier := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact I.empty_mem
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    have := I.iUnion_mem (fun n => {f n}) (fun n => h _)
    refine I.down _ _ this ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.2 ⟨n, rfl⟩

theorem union_mem {X : Type} (I : SigmaIdeal X) (s t : Set X) (hs : s ∈ I.carrier)
    (ht : t ∈ I.carrier) : s ∪ t ∈ I.carrier := by
  have := I.iUnion_mem (fun n => if n = 0 then s else t) (fun n => by
    by_cases h : n = 0 <;> simp [h, hs, ht])
  refine I.down _ _ this ?_
  rintro x (hx | hx)
  · exact Set.mem_iUnion.2 ⟨0, by simpa using hx⟩
  · exact Set.mem_iUnion.2 ⟨1, by simpa using hx⟩

theorem ulam (X : Type) [LinearOrder X] (hc : ∀ x : X, (Set.Iio x).Countable)
    (hu : ¬ (Set.univ : Set X).Countable) (I : SigmaIdeal X) (hI : Nontrivial I) :
    ∃ S : Set X, ¬ S.Countable ∧ ∃ A : X → Set X,
        (∀ ξ ∈ S, A ξ ∉ I.carrier) ∧
        (∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η → Disjoint (A ξ) (A η)) := by
  have h1 : ∀ x : X, ∃ f : X → ℕ, Set.InjOn f (Set.Iio x) :=
    fun x => Set.countable_iff_exists_injOn.1 (hc x)
  choose f hf using h1
  have h2 : ∀ ξ : X, ∃ n : ℕ, {x | ξ < x ∧ f x ξ = n} ∉ I.carrier := by
    intro ξ
    by_contra hcon
    push Not at hcon
    have h3 := I.iUnion_mem _ hcon
    have h4 : Set.Iio ξ ∪ {ξ} ∈ I.carrier :=
      countable_mem I hI.1 _ ((hc ξ).union (Set.countable_singleton ξ))
    refine hI.2 (I.down _ _ (union_mem I _ _ h3 h4) ?_)
    intro x _
    rcases lt_trichotomy x ξ with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Set.mem_iUnion.2 ⟨f x ξ, h, rfl⟩)
  choose g hg using h2
  have h5 : ∃ n : ℕ, ¬ {ξ | g ξ = n}.Countable := by
    by_contra hcon
    push Not at hcon
    refine hu ((Set.countable_iUnion hcon).mono ?_)
    intro x _
    exact Set.mem_iUnion.2 ⟨g x, rfl⟩
  obtain ⟨n, hn⟩ := h5
  refine ⟨_, hn, fun ξ => {x | ξ < x ∧ f x ξ = n}, ?_, ?_⟩
  · rintro ξ rfl
    exact hg ξ
  · intro ξ _ η _ hne
    rw [Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hne (hf x h1 h3 (h2.trans h4.symm))

theorem omega1_full (I : SigmaIdeal Omega1) (hI : Nontrivial I) :
      ∃ A : Omega1 → Set Omega1, (∀ ξ, A ξ ∉ I.carrier) ∧
        (∀ ξ η, ξ ≠ η → Disjoint (A ξ) (A η)) := by
  have hcard : Cardinal.mk Omega1 = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  obtain ⟨S, hS, A, hA, hd⟩ := ulam Omega1
    (fun x => (Cardinal.countable_iff_lt_aleph_one _).2 (Cardinal.mk_Iio_ord_toType x))
    (fun h => by
      have := (Cardinal.countable_iff_lt_aleph_one _).1 h
      rw [Cardinal.mk_univ, hcard] at this
      exact lt_irrefl _ this) I hI
  have hle : Cardinal.mk Omega1 ≤ Cardinal.mk S := by
    rw [hcard]
    exact not_lt.1 (fun h => hS ((Cardinal.countable_iff_lt_aleph_one _).2 h))
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hle
  exact ⟨fun ξ => A (e ξ), fun ξ => hA _ (e ξ).2, fun ξ η h =>
    hd _ (e ξ).2 _ (e η).2 (fun h' => h (e.injective (Subtype.ext h')))⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_208647.main := by
  refine ⟨fun X _ => ulam X, omega1_full, ?_⟩
  intro I hI hp
  obtain ⟨A, hA, hd⟩ := omega1_full I hI
  have hnt : _root_.Nontrivial OMA.S_mo_208647.Omega1 := by
    rw [← Cardinal.one_lt_iff_nontrivial, Cardinal.mk_ord_toType]
    exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph 1)
  obtain ⟨ξ, η, hne⟩ := hnt
  rcases hp (A ξ) with h | h
  · exact hA ξ h
  · exact hA η (I.down _ _ h (Set.disjoint_left.1 (hd ξ η hne).symm))
