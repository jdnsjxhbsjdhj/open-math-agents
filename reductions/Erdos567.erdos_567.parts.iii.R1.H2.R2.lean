import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R2

/-- Handshaking for an induced subgraph, counting the ambient edges in increasing order. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    (∑ x ∈ S, (S.filter (H.Adj x)).card) ≤
      2 * (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card

/-- Only embed the dense core. For maximum red degree D the core must have
minimum degree at least N/(2D) and order at most 4mD/N. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (m N : ℕ), 0 < N → K * m ≤ N →
    ∀ C : SimpleGraph (Fin N),
    (¬ ∃ v : Fin 5 → Fin N, Function.Injective v ∧
      C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧
      C.Adj (v 3) (v 4) ∧ C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)) →
    let D := univ.sup (fun y => (univ.filter (C.Adj y)).card)
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      (∑ x ∈ S, (S.filter (H.Adj x)).card) ≤ 2 * m →
      S.card * N ≤ 4 * m * D →
      (∀ x ∈ S, N ≤ 2 * (S.filter (H.Adj x)).card * D) →
      ∃ g : Fin n → Fin N, Set.InjOn g ↑S ∧
        ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬ C.Adj (g u) (g v)

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_iii_R1.H2 := by
  rintro hs ⟨K, hk⟩
  refine ⟨K + 4, by omega, ?_⟩
  intro n H hi C
  let m := (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  let N := (K + 4) * m
  change SimpleGraph (Fin N) at C
  have hn : n ≤ 2 * m := by
    calc
      n = ∑ _x : Fin n, (1 : ℕ) := by simp
      _ ≤ _ := (sum_le_sum (s := univ) (fun x _ => show 1 ≤
          (univ.filter (H.Adj x)).card from card_pos.mpr (by
            obtain ⟨w, hw⟩ := hi x
            exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩))).trans (hs n H univ)
  by_cases hz : n = 0
  · subst n
    exact Or.inr ⟨Fin.elim0, fun {x} => Fin.elim0 x, fun x => Fin.elim0 x⟩
  have hN : N = K * m + 4 * m := Nat.add_mul _ _ _
  by_cases hr : ∃ v : Fin 5 → Fin N, Function.Injective v ∧
      C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧
      C.Adj (v 3) (v 4) ∧ C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)
  · exact Or.inl hr
  right
  let D := univ.sup (fun y => (univ.filter (C.Adj y)).card)
  have embed (S : Finset (Fin n)) : ∃ g : Fin n → Fin N, Set.InjOn g ↑S ∧
      ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬ C.Adj (g u) (g v) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hd : ∀ x ∈ S, N ≤ 2 * (S.filter (H.Adj x)).card * D
      · apply hk m N (by omega) (by omega) C hr n H S (hs n H S) _ hd
        calc
          S.card * N = ∑ _x ∈ S, N := by simp
          _ ≤ ∑ x ∈ S, 2 * (S.filter (H.Adj x)).card * D := sum_le_sum hd
          _ = 2 * (∑ x ∈ S, (S.filter (H.Adj x)).card) * D := by
            rw [← sum_mul, ← mul_sum]
          _ ≤ 2 * (2 * m) * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hs n H S))
          _ = _ := by ring
      push Not at hd
      obtain ⟨x, hx, hl⟩ := hd
      obtain ⟨g, hg, hb⟩ := ih (S.erase x) (erase_ssubset hx)
      let A := S.filter (H.Adj x)
      let B := fun u => univ.filter (C.Adj (g u))
      let F := S.image g ∪ A.biUnion B
      have hf : F.card < (univ : Finset (Fin N)).card := by
        have ha : (A.biUnion B).card ≤ A.card * D := by
          calc
            _ ≤ ∑ u ∈ A, (B u).card := card_biUnion_le
            _ ≤ ∑ _u ∈ A, D := sum_le_sum fun u _ =>
              Finset.le_sup (f := fun y => (univ.filter (C.Adj y)).card) (mem_univ (g u))
            _ = _ := by simp
        have hsi : (S.image g).card ≤ n := card_image_le.trans (by simpa using card_le_univ S)
        have hlt : 2 * (A.card * D) < N := by rw [← Nat.mul_assoc]; exact hl
        rw [card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (card_union_le _ _) (by omega)
      obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card hf
      simp only [F, mem_union, mem_image, mem_biUnion, not_or, not_exists, not_and] at hy
      let f := Function.update g x y
      have fx : f x = y := Function.update_self _ _ _
      have fo (u : Fin n) (hu : u ≠ x) : f u = g u := Function.update_of_ne hu _ _
      have fresh (u : Fin n) (hu : u ∈ S) (h : H.Adj x u) : ¬ C.Adj y (g u) :=
        fun e => hy.2 u (mem_filter.mpr ⟨hu, h⟩) (mem_filter.mpr ⟨mem_univ _, e.symm⟩)
      refine ⟨f, ?_, ?_⟩
      · intro u hu v hv e
        by_cases a : u = x
        · subst u
          by_cases b : v = x
          · exact b.symm
          rw [fx, fo v b] at e
          exact (hy.1 v hv e.symm).elim
        by_cases b : v = x
        · subst v
          rw [fx, fo u a] at e
          exact (hy.1 u hu e).elim
        rw [fo u a, fo v b] at e
        exact hg (mem_erase.mpr ⟨a, hu⟩) (mem_erase.mpr ⟨b, hv⟩) e
      · intro u hu v hv e
        by_cases a : u = x
        · subst u
          rw [fx, fo v e.ne.symm]
          exact fresh v hv e
        by_cases b : v = x
        · subst v
          rw [fx, fo u a]
          exact fun h => fresh u hu e.symm h.symm
        rw [fo u a, fo v b]
        exact hb u (mem_erase.mpr ⟨a, hu⟩) v (mem_erase.mpr ⟨b, hv⟩) e
  obtain ⟨g, hg, hb⟩ := embed univ
  exact ⟨g, fun {u v} => hg (mem_univ u) (mem_univ v), fun u v => hb u (mem_univ _) v (mem_univ _)⟩

end OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R2
