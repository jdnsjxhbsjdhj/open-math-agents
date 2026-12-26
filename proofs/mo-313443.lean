import OMAStatements.S_mo_313443
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_313443 Finset

lemma dc {α β : Type} (A : Finset α) (B : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    ∑ a ∈ A, (B.filter fun b => r a b).card = ∑ b ∈ B, (A.filter fun a => r a b).card :=
  Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

variable {V : Type} [DecidableEq V]

lemma vcount (A : Finset V) (S : Finset (Finset V)) (k : ℕ)
    (h : ∀ s ∈ S, s ⊆ A ∧ s.card = k) :
    ∑ v ∈ A, (S.filter fun s => v ∈ s).card = S.card * k := by
  rw [dc A S (fun v s => v ∈ s), Finset.sum_const_nat]
  intro s hs
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (h s hs).1, (h s hs).2]

lemma fcount (A S : Finset (Finset V)) (j k : ℕ) (hA : ∀ a ∈ A, a.card = j)
    (h : ∀ s ∈ S, s.card = k ∧ s.powersetCard j ⊆ A) :
    ∑ a ∈ A, (S.filter fun s => a ⊆ s).card = S.card * k.choose j := by
  rw [dc A S (fun a s => a ⊆ s), Finset.sum_const_nat]
  intro s hs
  have : (A.filter fun a => a ⊆ s) = s.powersetCard j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, hA a h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(h s hs).2 (Finset.mem_powersetCard.2 ⟨h1, h2⟩), h1⟩
  rw [this, Finset.card_powersetCard, (h s hs).1]

lemma key (T : Finset (Finset V)) (hT : IsCombMfd T) : bdEuler T = 2 * euler T := by
  obtain ⟨h4, hco, hbe, hl⟩ := hT
  have sub : ∀ t ∈ T, t ⊆ verts T := fun t ht => Finset.subset_biUnion_of_mem id ht
  have hE : ∀ e ∈ edges T, e ⊆ verts T ∧ e.card = 2 := by
    intro e he
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 he
    rw [Finset.mem_powersetCard] at h
    exact ⟨h.1.trans (sub t ht), h.2⟩
  have hF : ∀ e ∈ tris T, e ⊆ verts T ∧ e.card = 3 := by
    intro e he
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 he
    rw [Finset.mem_powersetCard] at h
    exact ⟨h.1.trans (sub t ht), h.2⟩
  have hbF : ∀ f ∈ bdTris T, f ∈ tris T := fun f hf => (Finset.mem_filter.1 hf).1
  have hbV : bdVerts T ⊆ verts T :=
    Finset.biUnion_subset.2 fun f hf => (hF f (hbF f hf)).1
  have e1 := vcount (verts T) (edges T) 2 hE
  have e2 := vcount (verts T) (tris T) 3 hF
  have e3 := vcount (verts T) T 4 fun t ht => ⟨sub t ht, h4 t ht⟩
  have e4 := fcount (tris T) T 3 4 (fun f hf => (hF f hf).2)
    fun t ht => ⟨h4 t ht, Finset.subset_biUnion_of_mem (fun t => t.powersetCard 3) ht⟩
  have e5 := fcount (bdEdges T) (bdTris T) 2 3
    (fun e he => by
      obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 he
      exact (Finset.mem_powersetCard.1 h).2)
    fun f hf => ⟨(hF f (hbF f hf)).2,
      Finset.subset_biUnion_of_mem (fun t => t.powersetCard 2) hf⟩
  rw [Finset.sum_const_nat hbe] at e5
  have e6 : ∑ f ∈ tris T, (T.filter fun t => f ⊆ t).card + (bdTris T).card
      = (tris T).card * 2 := by
    rw [bdTris, Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_const_nat]
    intro f hf
    have := hco f hf
    unfold cofaces at *
    split_ifs <;> omega
  have e7 : ∑ v ∈ verts T, linkEuler T v = 2 * (verts T).card - (bdVerts T).card := by
    have : ((bdVerts T).card : ℤ) = ∑ v ∈ verts T, if v ∈ bdVerts T then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hbV]
      simp
    rw [Finset.sum_congr rfl hl, this, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun _ => (2 : ℤ)) (by intro v _; split_ifs <;> norm_num)]
    simp [mul_comm]
  simp only [linkEuler, Finset.sum_add_distrib, Finset.sum_sub_distrib] at e7
  rw [show Nat.choose 4 3 = 4 from rfl] at e4
  rw [show Nat.choose 3 2 = 3 from rfl] at e5
  zify at e1 e2 e3 e4 e5 e6
  unfold bdEuler euler
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_313443.main := by
  refine ⟨fun V _ T h => OMA_Helpers.key T h, fun V _ T h h1 => ?_, ?_⟩
  · have := OMA_Helpers.key T h
    omega
  · decide +kernel
