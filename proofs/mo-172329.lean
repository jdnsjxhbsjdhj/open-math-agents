import OMAStatements.S_mo_172329
import Mathlib
open OMA.S_mo_172329
namespace OMA_Helpers
open Classical in
noncomputable def T {A : Type} (E : Finset A) (i : ℕ) : Finset (Sq A) :=
  ((Finset.range (E.card + 1)).filter (fun k => k % 2 = i)).sigma
    (fun k => (Finset.univ : Finset (Fin k ↪ E)).map
      ⟨fun t => t.trans (Function.Embedding.subtype _), fun t u h => by
        ext j
        exact DFunLike.congr_fun h j⟩)

theorem mem_T {A : Type} (E : Finset A) (i : ℕ) (s : Sq A) :
    s ∈ T E i ↔ s ∈ S A i ∧ ∀ j, s.2 j ∈ E := by
  obtain ⟨k, t⟩ := s
  simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_map,
    Finset.mem_univ, true_and, S, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨_, h⟩, u, hu⟩
    refine ⟨h, fun j => ?_⟩
    rw [← hu]
    exact (u j).2
  · rintro ⟨h, hj⟩
    let u : Fin k ↪ E := ⟨fun j => ⟨t j, hj j⟩, fun a b hab => t.injective (congrArg Subtype.val hab)⟩
    have := Fintype.card_le_of_embedding u
    simp only [Fintype.card_fin, Fintype.card_coe] at this
    exact ⟨⟨by omega, h⟩, u, rfl⟩

theorem card_T {A : Type} (E : Finset A) (i : ℕ) :
    (T E i).card = ∑ k ∈ (Finset.range (E.card + 1)).filter (fun k => k % 2 = i),
      E.card.descFactorial k := by
  classical
  rw [T, Finset.card_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_map, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe]

def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.descFactorial k : ℤ)

theorem a_succ (n : ℕ) : a (n + 1) = 1 - (n + 1) * a n := by
  have key (k : ℕ) : (-1 : ℤ) ^ (k + 1) * ((n + 1).descFactorial (k + 1) : ℤ) =
      (-(n + 1 : ℤ)) * ((-1) ^ k * (n.descFactorial k : ℤ)) := by
    rw [Nat.succ_descFactorial_succ]
    push_cast
    ring
  unfold a
  rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun k _ => key k), ← Finset.mul_sum,
    Nat.descFactorial_zero]
  push_cast
  ring

theorem a_sign (k : ℕ) : 1 ≤ a (2 * k + 2) ∧ a (2 * k + 3) ≤ -1 := by
  have step (k : ℕ) (h : 1 ≤ a (2 * k + 2)) : a (2 * k + 3) ≤ -1 := by
    rw [a_succ]
    push_cast
    nlinarith
  induction k with
  | zero =>
    have h : 1 ≤ a (2 * 0 + 2) := by decide
    exact ⟨h, step 0 h⟩
  | succ k ih =>
    have h : 1 ≤ a (2 * (k + 1) + 2) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, a_succ]
      push_cast
      nlinarith [ih.2]
    exact ⟨h, step _ h⟩

theorem card_diff {A : Type} (E : Finset A) :
    ((T E 0).card : ℤ) - (T E 1).card = a E.card := by
  rw [card_T, card_T, a]
  push_cast
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
  · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]

theorem fixed {A : Type} [Infinite A] (E : Finset A) (s : Sq A)
    (h : ∀ g : Equiv.Perm A, (∀ a ∈ E, g a = a) → act g s = s) (j : Fin s.1) : s.2 j ∈ E := by
  classical
  by_contra hj
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert (s.2 j) E)
  rw [Finset.mem_insert, not_or] at hb
  have h1 := h (Equiv.swap (s.2 j) b) (fun x hx => Equiv.swap_apply_of_ne_of_ne
    (fun e => hj (e ▸ hx)) (fun e => hb.2 (e ▸ hx)))
  obtain ⟨k, t⟩ := s
  simp only [act, Sigma.mk.injEq, heq_eq_eq, true_and] at h1
  have h2 := DFunLike.congr_fun h1 j
  simp at h2
  exact hb.1 h2

theorem act_fix {A : Type} (E : Finset A) (s : Sq A) (h : ∀ j, s.2 j ∈ E)
    (g : Equiv.Perm A) (hg : ∀ a ∈ E, g a = a) : act g s = s := by
  obtain ⟨k, t⟩ := s
  simp only [act, Sigma.mk.injEq, heq_eq_eq, true_and]
  ext j
  exact hg _ (h j)

theorem le_card {A : Type} [Infinite A] {i j : ℕ} (h : Le (S A i) (S A j)) :
    ∃ E : Finset A, ∀ F, E ⊆ F → (T F i).card ≤ (T F j).card := by
  obtain ⟨f, ⟨E, hE⟩, hm, hi⟩ := h
  refine ⟨E, fun F hF => Finset.card_le_card_of_injOn f ?_ ?_⟩
  · intro s hs
    have hs := (mem_T F i s).mp hs
    refine (mem_T F j _).mpr ⟨hm hs.1, fixed F _ fun g hg => ?_⟩
    rw [← hE g (fun a ha => hg a (hF ha)) s hs.1, act_fix F s hs.2 g hg]
  · intro s hs t ht hst
    exact hi ((mem_T F i s).mp hs).1 ((mem_T F i t).mp ht).1 hst

theorem dfin {A : Type} [Infinite A] (i : ℕ) : DFin (S A i) := by
  rintro ⟨f, ⟨E, hE⟩, hm, hi⟩
  refine Set.infinite_range_of_injective hi ((T E i).finite_toSet.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact (mem_T E i _).mpr ⟨hm n, fixed E _ fun g hg => hE g hg n⟩

theorem inf {A : Type} [Infinite A] (i : ℕ) (h : i < 2) : (S A i).Infinite := by
  let f : ℕ → Sq A := fun n => ⟨2 * n + i, Fin.valEmbedding.trans (Infinite.natEmbedding A)⟩
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n hmn
    have : 2 * m + i = 2 * n + i := congrArg Sigma.fst hmn
    omega
  · intro n
    change (2 * n + i) % 2 = i
    omega
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_172329.main := by
  intro A _
  refine ⟨fun i hi => ⟨dfin i, inf i hi⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨E, hE⟩ := le_card h
    obtain ⟨F, hF, hc⟩ := Infinite.exists_superset_card_eq E (2 * E.card + 2) (by omega)
    have h1 := hE F hF
    have h2 := card_diff F
    have h3 := (a_sign E.card).1
    rw [hc] at h2
    omega
  · obtain ⟨E, hE⟩ := le_card h
    obtain ⟨F, hF, hc⟩ := Infinite.exists_superset_card_eq E (2 * E.card + 3) (by omega)
    have h1 := hE F hF
    have h2 := card_diff F
    have h3 := (a_sign E.card).2
    rw [hc] at h2
    omega
