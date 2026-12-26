import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1
import Mathlib

-- Problem: arxiv-2509.13432.R1.H2.R1.H2.R1.H1
-- Credit: @mjkang-estrella
/-!
For a prime number of vertices the hypotheses are contradictory, because such a digraph is
always aligned. Consider the relation of sharing an out-neighbour and the relation of sharing
an in-neighbour. The automorphisms supplied by vertex-transitivity preserve both relations, so
they map each equivalence class of their equivalence closures into another one. Hence all
classes of one closure have the same size, and that size divides the prime number of vertices.
Each closure relates two distinct vertices. For in-neighbours, take the two out-neighbours of
any vertex. For out-neighbours, otherwise one out-neighbour map would be injective, hence
surjective, and some vertex would have both out-neighbours equal. So the class size is not one,
and both closures relate every pair of vertices. The two closures therefore agree, contradicting
the non-alignment hypothesis. The in-neighbour case is the out-neighbour case of the reversed
digraph.
-/

open Finset in
-- The closure of sharing an out-neighbour is total on a vertex-transitive digraph with a prime
-- number of vertices, as soon as two distinct vertices share an out-neighbour.
theorem aligned_total {n : ℕ} (hp : n.Prime) (E : Fin n → Fin n → Prop)
    (hvt : OMA.S_arxiv_2509_13432.vertexTransitive E)
    (h : ∃ a b z, E a z ∧ E b z ∧ a ≠ b) (x y : Fin n) :
    Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y := by
  classical
  obtain ⟨a, b, z, ha, hb, hab⟩ := h
  let q := Quot.mk fun a b => ∃ z, E a z ∧ E b z
  let C x := univ.filter fun y => q y = q x
  have hc x y : (C x).card ≤ (C y).card := by
    obtain ⟨σ, rfl, hσ⟩ := hvt x y
    exact card_le_card_of_injOn σ (fun z hz => by
      simp [C] at hz ⊢
      exact congrArg (Quot.lift (q ∘ σ) fun a b ⟨z, ha, hb⟩ =>
        Quot.sound ⟨σ z, (hσ a z).2 ha, (hσ b z).2 hb⟩) hz) σ.injective.injOn
  have := (card_eq_sum_card_image q univ).trans (sum_const_nat fun t ht => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 ht
    exact (hc x a).antisymm (hc a x))
  rw [card_fin] at this
  have h := (hp.eq_one_or_self_of_dvd _ (Dvd.intro_left _ this.symm)).resolve_left
    (one_lt_card_iff.2 ⟨a, b, by simp [C, hab]; exact Quot.sound ⟨z, hb, ha⟩⟩).ne'
  exact Quot.eq.1 (filter_card_eq (((hc x a).antisymm (hc a x)).trans
    (h.trans (card_fin n).symm)) y (mem_univ y)).symm

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1.H1 := by
  intro n hn E _ _ hvt hdeg _ _ hnal hp _
  choose o1 o2 e1 e2 hne using fun v => (Set.one_lt_ncard_iff).1 (hdeg v).ge
  cases hnal fun x y => ⟨fun _ => aligned_total hp (fun a b => E b a)
    (fun x y => (hvt x y).imp fun σ h => ⟨h.1, fun u v => h.2 v u⟩)
    ⟨_, _, _, e1 ⟨0, hn⟩, e2 _, hne _⟩ x y,
    fun _ => aligned_total hp E hvt (by
      by_contra! key
      obtain ⟨w, hw⟩ := Finite.surjective_of_injective (f := o1)
        (fun a b h => key a b _ (e1 a) (h ▸ e1 b)) (o2 ⟨0, hn⟩)
      cases key w ⟨0, hn⟩ _ (e1 w) (hw ▸ e2 _)
      exact hne _ hw) x y⟩
