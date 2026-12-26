import OMAStatements.S_pure_price_of_stability_capacitated_directed_public_goods
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin

-- Problem: pure-price-of-stability-capacitated-directed-public-goods
-- Upstream: https://arxiv.org/abs/2511.11475
-- Credit: @EugeneDraitsev

namespace PublicGoods

open OMA.S_pure_price_of_stability_capacitated_directed_public_goods Finset

variable {n k : ℕ} {D : Fin n → Finset (Fin n)} {B S : Finset (Fin n)}

/- A buyer set B provides stars with centers i ∈ B and leaves M i \ B.
   For a collection F of centers keep the old equilibrium on the union W of
   their stars. Charge only the vertices of W that are not nominated by a
   retained buyer of S ∩ W. Take F maximal with at most k such vertices per
   center; outside F every star then costs k+1 to add, which leaves no room
   for overlap or for any new nomination of an unpaid vertex. -/
def star (B : Finset (Fin n)) (M : Fin n → Finset (Fin n)) (i : Fin n) :=
  insert i (M i \ B)

def costSet (S : Finset (Fin n)) (L : Fin n → Finset (Fin n)) (W : Finset (Fin n)) :=
  W \ (S ∩ W).biUnion L

theorem price (hk : 2 ≤ k) (hS : PureNash k D S) (hB : Buyer k D B) :
    ∃ T, PureNash k D T ∧ T.card ≤ k * B.card := by
  obtain ⟨L, legalS, pureS⟩ := hS
  obtain ⟨M, leg, cov⟩ := hB
  obtain ⟨F, hF, hmax⟩ := exists_max_image ((powerset B).filter fun F =>
    (costSet S L (F.biUnion (star B M))).card ≤ k * F.card) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [costSet]⟩⟩
  simp only [mem_filter, mem_powerset] at hF hmax
  obtain ⟨hF, hc⟩ := hF
  set W := F.biUnion (star B M) with hW
  -- saturation of every star outside F
  have sat (i) (hi : i ∈ B \ F) : M i \ B = M i ∧ Disjoint (costSet S L W) (star B M i) ∧
      costSet S L W ∪ star B M i ⊆ costSet S L (star B M i ∪ W) := by
    rw [mem_sdiff] at hi
    have : ¬_ := fun h => (hmax (insert i F) ⟨insert_subset hi.1 hF, h⟩).not_gt
      (card_lt_card (ssubset_insert hi.2))
    rw [biUnion_insert, ← hW, card_insert_of_notMem hi.2, Nat.mul_add_one] at this
    have sub : costSet S L (star B M i ∪ W) ⊆ costSet S L W ∪ star B M i := fun x hx =>
      (mem_union.1 (mem_sdiff.1 hx).1).elim (mem_union_right _) fun h => mem_union_left _
        (mem_sdiff.2 ⟨h, fun h' => (mem_sdiff.1 hx).2
          (biUnion_subset_biUnion_of_subset_left _ (inter_subset_inter_left subset_union_right) h')⟩)
    have := card_le_card sub
    have := card_union_le (costSet S L W) (star B M i)
    have := (leg i hi.1).2
    have := card_le_card (sdiff_subset (s := M i) (t := B))
    have := card_insert_le i (M i \ B)
    unfold star at *
    exact ⟨eq_of_subset_of_card_le sdiff_subset (by omega), card_union_eq_card_add_card.1 (by omega),
      (eq_of_subset_of_card_le sub (by omega)).ge⟩
  have hSW : S ∩ W ⊆ costSet S L W := fun v hv => mem_sdiff.2 ⟨(mem_inter.1 hv).2, fun h =>
    (mem_biUnion.1 h).elim fun i ⟨hi, hvi⟩ => (pureS v).2 ⟨i, (mem_inter.1 hi).1, hvi⟩ (mem_inter.1 hv).1⟩
  have far (i) (hi : i ∈ B \ F) : i ∉ W := fun h => by
    obtain ⟨j, hj, h⟩ := mem_biUnion.1 h
    rcases mem_insert.1 h with rfl | h
    exacts [(mem_sdiff.1 hi).2 hj, (mem_sdiff.1 h).2 (mem_sdiff.1 hi).1]
  have cover (v) (hv : v ∉ W) : ∃ j ∈ B \ F, v ∈ star B M j := by
    obtain ⟨j, hj, h⟩ : ∃ j ∈ B, v ∈ star B M j := if hb : v ∈ B then ⟨v, hb, mem_insert_self _ _⟩
      else (cov v hb).imp fun j h => ⟨h.1, mem_insert_of_mem (mem_sdiff.2 ⟨h.2, hb⟩)⟩
    exact ⟨j, mem_sdiff.2 ⟨hj, fun h' => hv (mem_biUnion.2 ⟨j, h', h⟩)⟩, h⟩
  -- the new equilibrium: S on W, the buyers of B \ F elsewhere
  refine ⟨S ∩ W ∪ B \ F, ⟨fun i => if i ∈ W then L i else M i, fun i hi => ?_,
    fun v => ⟨fun hv => ?_, ?_⟩⟩, ?_⟩
  · rcases mem_union.1 hi with h | h
    · simpa only [if_pos (mem_inter.1 h).2] using legalS i (mem_inter.1 h).1
    · simpa only [if_neg (far i h)] using leg i (mem_sdiff.1 h).1
  · by_cases hw : v ∈ W
    · obtain ⟨j, hj, hvj⟩ := (pureS v).1 fun hs => hv (mem_union_left _ (mem_inter.2 ⟨hs, hw⟩))
      by_cases hjw : j ∈ W
      · exact ⟨j, mem_union_left _ (mem_inter.2 ⟨hj, hjw⟩), by simpa only [if_pos hjw] using hvj⟩
      by_contra hn
      obtain ⟨i, hi, hji⟩ := cover j hjw
      refine (mem_sdiff.1 ((sat i hi).2.2 (mem_union_left _ (mem_sdiff.2 ⟨hw, fun h => ?_⟩)))).2
        (mem_biUnion.2 ⟨j, mem_inter.2 ⟨hj, mem_union_left _ hji⟩, hvj⟩)
      obtain ⟨j', hj', h⟩ := mem_biUnion.1 h
      exact hn ⟨j', mem_union_left _ hj', by simpa only [if_pos (mem_inter.1 hj').2] using h⟩
    · obtain ⟨j, hj, hvj⟩ := cover v hw
      rcases mem_insert.1 hvj with rfl | h
      · exact absurd (mem_union_right _ hj) hv
      · exact ⟨j, mem_union_right _ hj, by simpa only [if_neg (far j hj)] using (mem_sdiff.1 h).1⟩
  · rintro ⟨i, hi, hvi⟩ hv
    rcases mem_union.1 hi with hr | he
    · simp only [if_pos (mem_inter.1 hr).2] at hvi
      rcases mem_union.1 hv with hvr | hve
      · exact (pureS v).2 ⟨i, (mem_inter.1 hr).1, hvi⟩ (mem_inter.1 hvr).1
      · exact (mem_sdiff.1 ((sat v hve).2.2 (mem_union_right _ (mem_insert_self _ _)))).2
          (mem_biUnion.2 ⟨i, mem_inter.2 ⟨(mem_inter.1 hr).1, mem_union_right _ (mem_inter.1 hr).2⟩, hvi⟩)
    · simp only [if_neg (far i he)] at hvi
      rw [← (sat i he).1] at hvi
      rcases mem_union.1 hv with hvr | hve
      · exact disjoint_left.1 (sat i he).2.1 (hSW hvr) (mem_insert_of_mem hvi)
      · exact (mem_sdiff.1 hvi).2 (mem_sdiff.1 hve).1
  · rw [← card_sdiff_add_card_eq_card hF, Nat.mul_add]
    have := card_le_card hSW
    have := card_union_le (S ∩ W) (B \ F)
    have := Nat.le_mul_of_pos_left (B \ F).card (by omega : 0 < k)
    omega

end PublicGoods

theorem OMA.solution :
    type_of% @OMA.S_pure_price_of_stability_capacitated_directed_public_goods.main := by
  exact fun _ _ _ hk _ _ ⟨_, hS⟩ _ => PublicGoods.price hk hS
