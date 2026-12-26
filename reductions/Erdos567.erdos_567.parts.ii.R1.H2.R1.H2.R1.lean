import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1

namespace OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1

open scoped Classical
open Finset

/-- Pruning estimate from counting red three-stars. For sufficiently large c,
at least half the host has red degree O(N^(2/3)), leaving room for greedy steps. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ c : ℕ, k ≤ c → ∀ (n : ℕ), 6 < n → ∀ (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      let m := (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
      ∀ (N : ℕ), N = c * m → ∀ (C : SimpleGraph (Fin N)),
      ¬ (∃ a b : Fin 3 → Fin N, Function.Injective a ∧ Function.Injective b ∧
        (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) →
      ∃ (d D : ℕ) (S : Finset (Fin N)), m ≤ d^3 ∧ N ≤ 2 * S.card ∧
        n + d * D < S.card ∧ ∀ x ∈ S, (univ.filter (C.Adj x)).card ≤ D

/-- Only embed the high-degree core (at most 2m/d vertices for positive d).
The map is unconstrained off the core. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, k ≤ c ∧ ∀ (n : ℕ), 6 < n → ∀ (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      let m := (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
      ∀ (N : ℕ), N = c * m → ∀ (C : SimpleGraph (Fin N)),
      ¬ (∃ a b : Fin 3 → Fin N, Function.Injective a ∧ Function.Injective b ∧
        (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) →
      ∀ d : ℕ, m ≤ d^3 → ∀ S : Finset (Fin N), N ≤ 2 * S.card →
      let A := univ.filter (fun v => d < (univ.filter (H.Adj v)).card)
      ∃ f : Fin n → Fin N, (∀ v ∈ A, f v ∈ S) ∧
        (∀ u ∈ A, ∀ v ∈ A, f u = f v → u = v) ∧
        ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → ¬ C.Adj (f u) (f v)

lemma extend {n N d D : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (room : n + d * D < S.card)
    (bound : ∀ x ∈ S, (univ.filter (C.Adj x)).card ≤ D)
    (A : Finset (Fin n)) (low : ∀ v ∉ A, (univ.filter (H.Adj v)).card ≤ d)
    (f : Fin n → Fin N) (into : ∀ v ∈ A, f v ∈ S)
    (inj : ∀ u ∈ A, ∀ v ∈ A, f u = f v → u = v)
    (blue : ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → ¬ C.Adj (f u) (f v)) :
    ∃ g : Fin n → Fin N, Function.Injective g ∧
      ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v) := by
  by_cases full : ∀ v, v ∈ A
  · exact ⟨f, fun {u v} => inj u (full u) v (full v),
      fun u v => blue u (full u) v (full v)⟩
  push Not at full
  obtain ⟨x, hx⟩ := full
  let B := A.filter (H.Adj x)
  let R := fun v => univ.filter (C.Adj (f v))
  have hb : B.card ≤ d := le_trans (card_le_card
    (filter_subset_filter _ (subset_univ A))) (low x hx)
  have hr : (B.biUnion R).card ≤ d * D := calc
    _ ≤ ∑ v ∈ B, (R v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ B, D := sum_le_sum fun v hv =>
      bound _ (into v (mem_filter.mp hv).1)
    _ = B.card * D := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hb
  have ha : (A.image f).card ≤ n :=
    card_image_le.trans (by simpa using card_le_univ A)
  obtain ⟨y, hy, hf⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt ((card_union_le (A.image f) (B.biUnion R)).trans
      (Nat.add_le_add ha hr)) room)
  rw [mem_union, not_or] at hf
  have fresh (v : Fin n) (hv : v ∈ A) : y ≠ f v :=
    fun e => hf.1 (mem_image.mpr ⟨v, hv, e.symm⟩)
  have safe (v : Fin n) (hv : v ∈ A) (h : H.Adj x v) : ¬ C.Adj (f v) y :=
    fun e => hf.2 (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hv,h⟩,
      mem_filter.mpr ⟨mem_univ _, e⟩⟩)
  let g := Function.update f x y
  have gx : g x = y := Function.update_self ..
  have old (v : Fin n) (hv : v ∈ A) : g v = f v :=
    Function.update_of_ne (show v ≠ x from fun e => hx (e ▸ hv)) ..
  refine extend H C S room bound (insert x A) ?_ g ?_ ?_ ?_
  · exact fun v hv => low v (fun h => hv (mem_insert_of_mem h))
  · intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact gx.symm ▸ hy
    · rw [old v h]
      exact into v h
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl | h <;> rcases mem_insert.mp hv with rfl | j
    · exact fun _ => rfl
    · rw [gx, old v j]
      exact fun e => (fresh v j e).elim
    · rw [old u h, gx]
      exact fun e => (fresh u h e.symm).elim
    · rw [old u h, old v j]
      exact inj u h v j
  · intro u hu v hv e
    rcases mem_insert.mp hu with rfl | h <;> rcases mem_insert.mp hv with rfl | j
    · exact (e.ne rfl).elim
    · rw [gx, old v j]
      exact fun a => safe v j e a.symm
    · rw [old u h, gx]
      exact safe u h e.symm
    · rw [old u h, old v j]
      exact blue u h v j e
termination_by n - A.card
decreasing_by
  rw [card_insert_of_notMem hx]
  have := card_le_univ (insert x A)
  rw [card_insert_of_notMem hx, Fintype.card_fin] at this
  omega

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1.H2 := by
  rintro ⟨k, prune⟩ core
  obtain ⟨c, hc, embed⟩ := core (k + 1)
  refine ⟨c, by omega, ?_⟩
  intro n hn H hi C
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨d, D, S, hd, hs, room, bound⟩ :=
    prune c (by omega) n hn H hi _ rfl C no
  obtain ⟨f, into, inj, blue⟩ := embed n hn H hi _ rfl C no d hd S hs
  exact extend H C S room bound _ (by simp) f into inj blue

end OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1
