import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2

/-!
Each edge carries a block index and a sign. A bit per block decides which
sign is red. A set seeing both signs in one block is automatically safe.
Otherwise only the untouched blocks can vary after specifying a colour.
The factor two in the weight allows either colour, even for an empty edge set.
-/

namespace OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- A union of two Boolean cylinders. In the consistent case, restriction
to the free coordinates and a choice of colour encode every solution. -/
def H1 : Prop :=
  ∀ (d : ℕ) (R : Fin d → Bool → Prop),
    (univ.filter (fun x : Fin d → Bool =>
      (∀ i b, R i b → x i = b) ∨ (∀ i b, R i b → x i ≠ b))).card ≤
      if ∃ i, R i true ∧ R i false then 0
      else 2 * 2 ^ (univ.filter (fun i => ¬ ∃ b, R i b)).card

/-- Find a signed partition with small total weight. This is a deterministic
covering problem on pairs, with no choice of the block bits required. -/
def H2 : Prop :=
  ∀ a K : ℕ, 1 ≤ a → ∃ k : ℕ, max 1 K ≤ k ∧
    let n : ℕ := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
    ∃ (d : ℕ) (L : Sym2 (Fin (2 * n)) → Fin d × Bool),
      let seen := fun (S : Finset (Fin (2 * n))) (i : Fin d) (b : Bool) =>
        ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ L s(u, v) = (i, b)
      let weight := fun (R : Fin d → Bool → Prop) =>
        if ∃ i, R i true ∧ R i false then 0
        else 2 * 2 ^ (univ.filter (fun i => ¬ ∃ b, R i b)).card
      (∑ S ∈ (univ : Finset (Fin (2 * n))).powersetCard k, weight (seen S)) ≤
        2 ^ d * n

lemma extract_graph (h : H1) {m d : ℕ} (L : Sym2 (Fin m) → Fin d × Bool)
    (F : Finset (Finset (Fin m))) (B : ℕ)
    (budget :
      let seen := fun (S : Finset (Fin m)) (i : Fin d) (b : Bool) =>
        ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ L s(u, v) = (i, b)
      let weight := fun (R : Fin d → Bool → Prop) =>
        if ∃ i, R i true ∧ R i false then 0
        else 2 * 2 ^ (univ.filter (fun i => ¬ ∃ b, R i b)).card
      (∑ S ∈ F, weight (seen S)) ≤ 2 ^ d * B) :
    ∃ G : SimpleGraph (Fin m), (F.filter (fun S : Finset (Fin m) =>
      G.IsClique (S : Set (Fin m)) ∨ Gᶜ.IsClique (S : Set (Fin m)))).card ≤ B := by
  let seen := fun (S : Finset (Fin m)) (i : Fin d) (b : Bool) =>
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ L s(u, v) = (i, b)
  let weight := fun (R : Fin d → Bool → Prop) =>
    if ∃ i, R i true ∧ R i false then 0
    else 2 * 2 ^ (univ.filter (fun i => ¬ ∃ b, R i b)).card
  let paint := fun (x : Fin d → Bool) => (show SimpleGraph (Fin m) from {
    Adj u v := u ≠ v ∧ x (L s(u, v)).1 = (L s(u, v)).2
    symm := by
      constructor
      intro u v hadj
      rw [Sym2.eq_swap]
      exact ⟨hadj.1.symm, hadj.2⟩
    loopless := ⟨fun u h => h.1 rfl⟩
  })
  let P := fun (x : Fin d → Bool) (S : Finset (Fin m)) =>
    (paint x).IsClique (S : Set (Fin m)) ∨ (paint x)ᶜ.IsClique (S : Set (Fin m))
  have bound (S : Finset (Fin m)) :
      (univ.filter (fun x => P x S)).card ≤ weight (seen S) := by
    apply le_trans _ (h d (seen S))
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with hc | hc
    · left
      rintro i b ⟨u, hu, v, hv, huv, he⟩
      have e : x (L s(u, v)).1 = (L s(u, v)).2 := (hc hu hv huv).2
      simpa only [he] using e
    · right
      rintro i b ⟨u, hu, v, hv, huv, he⟩
      intro eq
      apply (hc hu hv huv).2
      exact ⟨huv, by rw [he]; exact eq⟩
  by_contra! bad
  have strict : (∑ _x : Fin d → Bool, B) <
      ∑ x : Fin d → Bool, (F.filter (P x)).card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun x _ => by
      apply lt_of_lt_of_le (bad (paint x))
      apply card_le_card
      intro S hs
      simp only [mem_filter] at hs ⊢
      exact hs)
  have upper : (∑ x : Fin d → Bool, (F.filter (P x)).card) ≤ 2 ^ d * B := by
    calc
      _ = ∑ S ∈ F, (univ.filter (fun x => P x S)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ _ := (sum_le_sum (fun S _ => bound S)).trans budget
  exact (lt_irrefl (2 ^ d * B)) (by simpa [Fintype.card_fun] using strict.trans_le upper)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2_H1_R2.H2 := by
  intro h t a K ha
  obtain ⟨k, hk, d, L, hb⟩ := t a K ha
  refine ⟨k, hk, ?_⟩
  dsimp only
  obtain ⟨G, hg⟩ := extract_graph h L (univ.powersetCard k) _ hb
  refine ⟨_, G, le_rfl, ?_⟩
  rw [mul_comm _ (Nat.choose _ _)]
  exact Nat.mul_le_mul_left _ hg

end OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1
