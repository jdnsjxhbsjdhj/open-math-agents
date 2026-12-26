import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4_H2_R1

namespace OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1_H2_R1

open scoped Classical

/-- A random cut retains a constant fraction of prescribed disjoint pairs.
Each pair imposes at most 2t independent binary constraints. -/
def H1 : Prop :=
  ∀ n t : ℕ, ∀ F : Finset (Finset (Fin n)), ∀ W : Finset (Fin n) → Finset (Fin n),
    (∀ e ∈ F, e.card = t ∧ (W e).card ≤ t ∧ Disjoint e (W e)) →
    ∃ S : Finset (Fin n),
      F.card ≤ 2 ^ (2 * t) * (F.filter fun e => e ⊆ S ∧ Disjoint S (W e)).card

/-- Bound a family inside S whose entire lower shadow is also covered by
edges crossing the cut in exactly one vertex. -/
def H2 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset (Fin n), ∀ A B : Finset (Finset (Fin n)),
      (∀ e ∈ A, e.card = t ∧ e ⊆ S) →
      (∀ b ∈ B, b.card = t ∧ (b \ S).card = 1) →
      (∀ e ∈ A, ∀ p ∈ e.powersetCard (t - 1), ∃ b ∈ B, p ⊆ b) →
      ¬ (A ∪ B).HasRepeatedDisjointUnion →
      k * A.card ≤ n.choose (t - 1)

theorem main : H1 → H2 → OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1.H2 := by
  intro cut bound t ht m hm
  obtain ⟨N, hN⟩ := bound t ht (m * 2 ^ (2 * t)) (Nat.mul_pos hm (by positivity))
  refine ⟨N, ?_⟩
  intro n hn H hu hf
  let F := H.filter fun e => ∀ p ∈ e.powersetCard (t - 1),
    2 ≤ (H.filter fun b => p ⊆ b).card
  have wit : ∀ e ∈ F, ∃ w : Finset (Fin n), w.card ≤ t ∧ Disjoint e w ∧
      ∀ p ∈ e.powersetCard (t - 1), ∃ x ∈ w, insert x p ∈ H := by
    intro e he
    obtain ⟨heH, hd⟩ := Finset.mem_filter.mp he
    have et := hu e heH
    have one : ∀ p ∈ e.powersetCard (t - 1), ∃ x : Fin n, x ∉ e ∧ insert x p ∈ H := by
      intro p hp
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hd p hp)
      obtain ⟨c, hc, hce⟩ : ∃ c ∈ H.filter (fun b => p ⊆ b), c ≠ e := by
        by_cases h : a = e
        · exact ⟨b, hb, h ▸ hab.symm⟩
        · exact ⟨a, ha, h⟩
      obtain ⟨hcH, pc⟩ := Finset.mem_filter.mp hc
      obtain ⟨pe, pt⟩ := Finset.mem_powersetCard.mp hp
      have ct := hu c hcH
      have ns : ¬ c ⊆ e := fun h => hce (Finset.eq_of_subset_of_card_le h (by omega))
      obtain ⟨x, xc, xe⟩ := Finset.not_subset.mp ns
      have eq : insert x p = c := by
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset xc pc)
        rw [Finset.card_insert_of_notMem (fun h => xe (pe h))]
        omega
      exact ⟨x, xe, eq.symm ▸ hcH⟩
    obtain ⟨v, _⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    letI : Nonempty (Fin n) := ⟨v⟩
    choose! f hfx hfh using one
    refine ⟨(e.powersetCard (t - 1)).image f, Finset.card_image_le.trans ?_, ?_, ?_⟩
    · rw [Finset.card_powersetCard, et, Nat.choose_symm (by omega : 1 ≤ t), Nat.choose_one_right]
    · rw [Finset.disjoint_left]
      intro x hx hxw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxw
      exact hfx p hp hx
    · exact fun p hp => ⟨f p, Finset.mem_image_of_mem f hp, hfh p hp⟩
  choose! W hw hd hwit using wit
  obtain ⟨S, hs⟩ := cut n t F W fun e he =>
    ⟨hu e (Finset.mem_filter.mp he).1, hw e he, hd e he⟩
  let A := F.filter fun e => e ⊆ S ∧ Disjoint S (W e)
  let B := H.filter fun b => (b \ S).card = 1
  have sub : A ⊆ H := (Finset.filter_subset _ F).trans (Finset.filter_subset _ H)
  change m * F.card ≤ _
  refine (Nat.mul_le_mul_left m hs).trans ?_
  rw [← Nat.mul_assoc]
  apply hN n hn S A B
  · exact fun e he => ⟨hu e (sub he), (Finset.mem_filter.mp he).2.1⟩
  · exact fun b hb => ⟨hu b (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
  · intro e he p hp
    obtain ⟨heF, es, ds⟩ := Finset.mem_filter.mp he
    obtain ⟨x, hx, hxp⟩ := hwit e heF p hp
    refine ⟨insert x p, Finset.mem_filter.mpr ⟨hxp, ?_⟩, Finset.subset_insert _ _⟩
    have xs : x ∉ S := fun h => Finset.disjoint_left.mp ds h hx
    have ps := (Finset.mem_powersetCard.mp hp).1.trans es
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  · have inc : A ∪ B ⊆ H := Finset.union_subset sub (Finset.filter_subset _ H)
    rintro ⟨a, ha, b, hb, c, hc, d, hd', rest⟩
    exact hf ⟨a, inc ha, b, inc hb, c, inc hc, d, inc hd', rest⟩

end OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1_H2_R1
