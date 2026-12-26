import OMAReductions.R_oeis_a341822_R1_H2_R1
import Mathlib

/-!
# Hitting every forward path twice

Credit: @Zihanbubu. Source: https://oeis.org/A341822 (statement by
@jarrettbranch). See Loh, arXiv:1505.07312, and Gowers and Long,
arXiv:1609.08688 for the directed-path perspective. The forbidden
alternation is from the reduction by @oglesbyn.

Keep just one word x. Color forward edges with two colors. For a
fixed word, every path of n edges gives a hyperedge consisting of
its x-rises. H2 concerns two-colorability of this hypergraph: every
hyperedge must see both colors. The other two words are eliminated.
To recover one of them, delete the rises of one color and rank by
path lengths in the remaining graph. H1 states the rank principle.
-/

namespace OMA.R_oeis_a341822_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a341822
open scoped Topology

def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → ∀ E : Fin m → Fin m → Prop,
    (¬ ∃ f : ℕ → Fin m, ∀ j < n, E (f j) (f (j+1))) →
    ∃ y : Fin m → Fin n, ∀ i j, E i j → y i < y j

def H2 : Prop :=
  ∀ n m : ℕ, 7 < n → 4 ≤ m →
  let hits := fun (x : Fin m → Fin n) (c : Fin m → Fin m → Bool) =>
    ∀ (f : ℕ → Fin m), (∀ j < n, f j < f (j+1)) →
      ∀ b : Bool, ∃ j < n, x (f j) < x (f (j+1)) ∧ c (f j) (f (j+1)) = b
  (∃ (x : Fin m → Fin n) (c : Fin m → Fin m → Bool),
      (¬ ∀ i j, i < j → x i ≤ x j) ∧ hits x c) →
    ∃ (x : Fin m → Fin n) (c : Fin m → Fin m → Bool), hits x c ∧
      ∀ i j k l, i < j → j < k → k < l →
        x i = x k → x j = x l → ¬ x i < x j

theorem main : H1 → H2 → OMA.R_oeis_a341822_R1_H2_R1.H2 := by
  intro rank norm n l hn hl hm hnm
  let x := fun i : Fin l.length => (l.get i).1
  let y := fun i : Fin l.length => (l.get i).2.1
  let z := fun i : Fin l.length => (l.get i).2.2
  let c := fun i j => decide (y i < y j)
  have stop (f : ℕ → Fin n) : ¬ ∀ j < n, f j < f (j+1) := by
    intro h
    have bound (j : ℕ) (hj : j ≤ n) : j ≤ (f j).val := by
      induction j with
      | zero => omega
      | succ j ih =>
        have e := h j (by omega)
        have := ih (by omega)
        omega
    exact (Nat.not_le_of_gt (f n).isLt) (bound n le_rfl)
  have rise (i j : Fin l.length) (h : i < j) :
      x i < x j ∧ y i < y j ∨ x i < x j ∧ z i < z j ∨ y i < y j ∧ z i < z j :=
    List.pairwise_iff_get.mp hl i j h
  have hits (f : ℕ → Fin l.length) (hf : ∀ j < n, f j < f (j+1)) (b : Bool) :
      ∃ j < n, x (f j) < x (f (j+1)) ∧ c (f j) (f (j+1)) = b := by
    by_contra no
    have test (j : ℕ) (hj : j < n) (hx : x (f j) < x (f (j+1))) :
        c (f j) (f (j+1)) ≠ b := fun e => no ⟨j,hj,hx,e⟩
    cases b
    · apply stop (y ∘ f)
      intro j hj
      rcases rise _ _ (hf j hj) with h|h|h
      · exact h.2
      · by_contra hy
        exact test j hj h.1 (decide_eq_false hy)
      · exact h.1
    · apply stop (z ∘ f)
      intro j hj
      rcases rise _ _ (hf j hj) with h|h|h
      · exact (test j hj h.1 (decide_eq_true h.2)).elim
      · exact h.2
      · exact h.2
  obtain ⟨w,col,good,avoid⟩ := norm n l.length hn hm ⟨x,c,hnm,hits⟩
  have build (b : Bool) : ∃ u : Fin l.length → Fin n, ∀ i j,
      i < j ∧ ¬ (w i < w j ∧ col i j = b) → u i < u j := by
    apply rank n l.length (by omega) (fun i j => i < j ∧ ¬ (w i < w j ∧ col i j = b))
    rintro ⟨f,hf⟩
    obtain ⟨j,hj,h⟩ := good f (fun j hj => (hf j hj).1) b
    exact (hf j hj).2 h
  obtain ⟨u,hu⟩ := build false
  obtain ⟨v,hv⟩ := build true
  refine ⟨List.ofFn (fun i => (w i,u i,v i)),List.length_ofFn,?_,?_⟩
  · rw [List.pairwise_ofFn]
    intro i j ij
    by_cases hw : w i < w j
    · cases he : col i j with
      | false => exact Or.inr (Or.inl ⟨hw,hv i j ⟨ij,by simp [he]⟩⟩)
      | true => exact Or.inl ⟨hw,hu i j ⟨ij,by simp [he]⟩⟩
    · exact Or.inr (Or.inr ⟨hu i j ⟨ij,by simp [hw]⟩,hv i j ⟨ij,by simp [hw]⟩⟩)
  intro i j k a ij jk ka
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  exact avoid _ _ _ _ ij jk ka

end OMA.R_oeis_a341822_R1_H2_R1_H2_R1
