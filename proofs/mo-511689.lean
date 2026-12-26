import OMAStatements.S_mo_511689
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_511689

variable {g : ℕ → ℕ → ℕ}

theorem le_to : ∀ n s t, le g n s t → s ≤ t
  | 0, _, _, h => h
  | n + 1, s, t, h => le_to n s t h.1

theorem le_refl' : ∀ n s, le g n s s
  | 0, s => Nat.le_refl s
  | n + 1, s => ⟨le_refl' n s, fun u h1 h2 h3 =>
      absurd (Nat.le_antisymm (le_to n _ _ h2) (le_to n _ _ h1)) h3⟩

theorem tc : ∀ n, (∀ r s t, le g n r s → le g n s t → le g n r t) ∧
    (∀ r s t, le g n r t → le g n s t → r ≤ s → le g n r s)
  | 0 => ⟨fun _ _ _ h1 h2 => Nat.le_trans h1 h2, fun _ _ _ _ _ h => h⟩
  | n + 1 => by
    obtain ⟨tr, ch⟩ := tc n
    refine ⟨?_, ?_⟩
    · intro r s t h1 h2
      refine ⟨tr _ _ _ h1.1 h2.1, fun u hu1 hu2 hne => ?_⟩
      rcases Nat.le_total u s with h | h
      · exact h1.2 u hu1 (ch _ _ _ hu2 h2.1 h) hne
      · have hsu := ch _ _ _ h2.1 hu2 h
        by_cases e : u = s
        · subst e; exact h1.2 u hu1 (le_refl' n u) hne
        · have h3 := h2.2 u hsu hu2 e
          by_cases e' : s = r
          · subst e'; exact h3
          · exact (h1.2 s h1.1 (le_refl' n s) e').trans h3
    · intro r s t h1 h2 h
      exact ⟨ch _ _ _ h1.1 h2.1 h, fun u hu1 hu2 hne => h1.2 u hu1 (tr _ _ _ hu2 h2.1) hne⟩

theorem true_closed : ∀ n, (∀ s ∈ TrueStage g n, ∀ t ∈ TrueStage g n, s ≤ t → le g n s t) ∧
    (∀ s, ∀ t ∈ TrueStage g n, le g n s t → s ∈ TrueStage g n)
  | 0 => ⟨fun _ _ _ _ h => h, fun _ _ _ _ => trivial⟩
  | n + 1 => by
    obtain ⟨c, d⟩ := true_closed n
    refine ⟨?_, ?_⟩
    · intro s hs t ht h
      refine ⟨c s hs.1 t ht.1 h, fun u hu1 hu2 hne => ?_⟩
      exact hs.2 u (d u t ht.1 hu2) (lt_of_le_of_ne (le_to n _ _ hu1) (Ne.symm hne))
    · intro s t ht h
      have hs := d s t ht.1 h.1
      refine ⟨hs, fun u hu hsu => ?_⟩
      rcases Nat.lt_or_ge t u with h' | h'
      · have h3 := ht.2 u hu h'
        by_cases e : t = s
        · subst e; exact h3
        · exact (h.2 t h.1 (le_refl' n t) e).trans h3
      · exact h.2 u (c s hs u hu hsu.le) (c u hu t ht.1 h') hsu.ne'

theorem true_inf (hg : ∀ n s t, le g n s t → s ≠ t → g n s ≠ g n t) :
    ∀ n, (TrueStage g n).Infinite
  | 0 => Set.infinite_univ
  | n + 1 => by
    have ih := true_inf hg n
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨N, hN⟩
    have hne : ∃ v, ∃ s ∈ TrueStage g n, N < s ∧ g n s = v := by
      obtain ⟨s, hs, h⟩ := ih.exists_gt N
      exact ⟨_, s, hs, h, rfl⟩
    classical
    obtain ⟨s, hs, hNs, hv⟩ := Nat.find_spec hne
    have : s ∈ TrueStage g (n + 1) := by
      refine ⟨hs, fun u hu hsu => ?_⟩
      have h1 := Nat.find_min' hne ⟨u, hu, hNs.trans hsu, rfl⟩
      have h2 := hg n s u ((true_closed n).1 s hs u hu hsu.le) hsu.ne
      omega
    exact absurd (hN this) (by omega)

theorem chain_sub : ∀ n, ∀ H : Set ℕ, H.Infinite →
    (∀ s ∈ H, ∀ t ∈ H, s ≤ t → le g n s t) → H ⊆ TrueStage g n
  | 0, _, _, _ => fun _ _ => trivial
  | n + 1, H, hi, hc => by
    have hsub := chain_sub n H hi (fun s hs t ht h => (hc s hs t ht h).1)
    intro s hs
    refine ⟨hsub hs, fun u hu hsu => ?_⟩
    obtain ⟨t, ht, hut⟩ := hi.exists_gt u
    exact (hc s hs t ht (hsu.trans hut).le).2 u ((true_closed n).1 _ (hsub hs) _ hu hsu.le)
      ((true_closed n).1 _ hu _ (hsub ht) hut.le) hsu.ne'

theorem prim (hp : ∀ k, Primrec (g k)) : ∀ n, PrimrecRel (le g n)
  | 0 => Primrec.nat_le
  | n + 1 => by
    have ih := prim hp n
    have hR : PrimrecRel (fun (u : ℕ) (p : ℕ × ℕ) =>
        ¬ le g n p.1 u ∨ ¬ le g n u p.2 ∨ u = p.1 ∨ g n p.1 < g n u) := by
      have hs : Primrec (fun q : ℕ × (ℕ × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
      have ht : Primrec (fun q : ℕ × (ℕ × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
      exact (ih.comp hs Primrec.fst).not.or ((ih.comp Primrec.fst ht).not.or
        ((Primrec.eq.comp Primrec.fst hs).or
          (Primrec.nat_lt.comp ((hp n).comp hs) ((hp n).comp Primrec.fst))))
    have h2 : PrimrecPred (fun p : ℕ × ℕ => ∀ u ∈ List.range (p.2 + 1),
        ¬ le g n p.1 u ∨ ¬ le g n u p.2 ∨ u = p.1 ∨ g n p.1 < g n u) :=
      hR.forall_mem_list.comp
        (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.id
    refine PrimrecPred.of_eq (PrimrecPred.and ih h2) ?_
    rintro ⟨s, t⟩
    refine and_congr Iff.rfl ⟨fun h u h1 h2 h3 => ?_, fun h u _ => ?_⟩
    · have := h u (List.mem_range.2 (Nat.lt_succ_of_le (le_to n _ _ h2)))
      tauto
    · have := h u
      dsimp only
      tauto

end OMA_Helpers

open OMA.S_mo_511689 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_511689.main := by
  intro g hg n
  refine ⟨⟨le_refl' n, (tc n).1, le_to n, fun _ _ h => h.1, ?_⟩, ?_,
    ⟨true_inf hg n, (true_closed n).1, (true_closed n).2, chain_sub n⟩, ?_, fun hp => prim hp n⟩
  · intro r s t h1 h2 h3
    exact ⟨h1, fun u hu1 hu2 hne => h3.2 u hu1 ((tc n).1 _ _ _ hu2 h2) hne⟩
  · intro r s t h1 h2
    exact (Nat.le_total r s).imp ((tc n).2 _ _ _ h1 h2) ((tc n).2 _ _ _ h2 h1)
  · intro s hs x hx
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, (true_closed n).1 u hu s hs.1 ?_, rfl⟩
      by_contra h
      have := hs.2 u hu (not_le.1 h)
      omega
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (true_closed n).2 u s hs.1 hu, rfl⟩
