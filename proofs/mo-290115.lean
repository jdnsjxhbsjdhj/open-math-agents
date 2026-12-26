import OMAStatements.S_mo_290115
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_290115 Finset

lemma star_sum {V : Type*} [DecidableEq V] (K : FinSimpCx V) (f : ℕ → ℚ) (v : V)
    (hv : v ∈ vertices K) :
    ∑ σ ∈ K.faces with v ∈ σ, f σ.card = f 1 + ∑ τ ∈ link K v, f (τ.card + 1) := by
  have hs : ({v} : Finset V) ∈ K.faces := by
    obtain ⟨σ, hσ, hvσ⟩ := mem_biUnion.mp hv
    exact K.down_closed σ hσ _ (singleton_subset_iff.mpr hvσ) (singleton_nonempty v)
  have he : K.faces.filter (fun σ => v ∈ σ) = insert {v} ((link K v).image (insert v)) := by
    ext σ
    simp only [link, mem_filter, mem_insert, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : σ = {v}
      · exact Or.inl h
      · right
        refine ⟨σ.erase v, ⟨K.down_closed σ h1 _ (erase_subset _ _) ?_, notMem_erase _ _, ?_⟩, insert_erase h2⟩
        · rw [nonempty_iff_ne_empty]
          intro h0
          rcases (erase_eq_empty_iff σ v).mp h0 with h3 | h3
          · simp [h3] at h2
          · exact h h3
        · rwa [insert_erase h2]
    · rintro (rfl | ⟨τ, ⟨_, _, h⟩, rfl⟩)
      · exact ⟨hs, mem_singleton_self v⟩
      · exact ⟨h, mem_insert_self _ _⟩
  have hn : ({v} : Finset V) ∉ (link K v).image (insert v) := by
    intro h
    obtain ⟨τ, h1, h2⟩ := mem_image.mp h
    obtain ⟨h3, h4, _⟩ := mem_filter.mp h1
    obtain ⟨x, hx⟩ := K.nonempty_mem τ h3
    have : x ∈ ({v} : Finset V) := h2 ▸ mem_insert_of_mem hx
    rw [mem_singleton] at this
    exact h4 (this ▸ hx)
  rw [he, sum_insert hn, card_singleton, sum_image]
  · congr 1
    refine sum_congr rfl fun τ h => ?_
    rw [card_insert_of_notMem (mem_filter.mp h).2.1]
  · intro a ha b hb hab
    have h1 := (mem_filter.mp ha).2.1
    have h2 := (mem_filter.mp hb).2.1
    have h3 : insert v a = insert v b := hab
    rw [← erase_insert h1, h3, erase_insert h2]

lemma local_sum {V : Type*} [DecidableEq V] (K : FinSimpCx V) (f : ℕ → ℚ) :
    ∑ σ ∈ K.faces, (σ.card : ℚ) * f σ.card =
      ∑ v ∈ vertices K, (f 1 + ∑ τ ∈ link K v, f (τ.card + 1)) := by
  rw [← sum_congr rfl (fun v hv => star_sum K f v hv)]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun σ hσ => ?_
  rw [← sum_filter]
  have : (vertices K).filter (fun v => v ∈ σ) = σ := by
    ext v
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => mem_biUnion.mpr ⟨σ, hσ, h⟩
  rw [this, sum_const, nsmul_eq_mul]

lemma count {V : Type*} [DecidableEq V] (K : FinSimpCx V) (h : IsClosed2Cx K) :
    2 * (K.faces.filter (fun e => e.card = 2)).card =
      3 * (K.faces.filter (fun e => e.card = 3)).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := K.faces.filter (fun e => e.card = 2)) (t := K.faces.filter (fun e => e.card = 3))
    (fun e f => e ⊆ f)
  rw [sum_const_nat (m := 2), sum_const_nat (m := 3)] at this
  · omega
  · intro f hf
    obtain ⟨h1, h2⟩ := mem_filter.mp hf
    have : bipartiteBelow (fun e f => e ⊆ f) (K.faces.filter (fun e => e.card = 2)) f
        = powersetCard 2 f := by
      ext e
      simp only [bipartiteBelow, mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨_, a⟩, b⟩
        exact ⟨b, a⟩
      · rintro ⟨b, a⟩
        exact ⟨⟨K.down_closed f h1 e b (card_pos.mp (by omega)), a⟩, b⟩
    rw [this, card_powersetCard, h2]
    rfl
  · intro e he
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    rw [← h.2 e h1 h2, bipartiteAbove, filter_filter]

lemma neg_pow_pred (k : ℕ) (h : 0 < k) : (-1 : ℚ) ^ (k - 1) = -(-1) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp [pow_succ]

lemma std (n : ℕ) : eulerChar (OMA.S_mo_290115.stdSimplex n) = 1 := by
  have h := sum_powerset_neg_one_pow_card_of_nonempty (x := (univ : Finset (Fin (n + 1)))) univ_nonempty
  have h' : ∑ m ∈ (univ : Finset (Fin (n + 1))).powerset, (-1 : ℚ) ^ m.card = 0 := by
    exact_mod_cast h
  have he : (OMA.S_mo_290115.stdSimplex n).faces =
      (univ : Finset (Fin (n + 1))).powerset.erase ∅ := by
    ext σ
    simp [OMA.S_mo_290115.stdSimplex, nonempty_iff_ne_empty]
  rw [← add_sum_erase _ _ (empty_mem_powerset _), ← he] at h'
  unfold eulerChar
  rw [sum_congr rfl fun σ hσ => neg_pow_pred σ.card
    (card_pos.mpr ((OMA.S_mo_290115.stdSimplex n).nonempty_mem σ hσ)), sum_neg_distrib]
  simp only [card_empty, pow_zero] at h'
  linarith

lemma bdry (n : ℕ) : eulerChar (bdrySimplex n) = 1 + (-1 : ℚ) ^ n := by
  have h := std (n + 1)
  have he : (bdrySimplex n).faces = (OMA.S_mo_290115.stdSimplex (n + 1)).faces.erase univ := by
    ext σ
    have : σ.card < n + 2 ↔ σ ≠ univ := by
      rw [← card_lt_iff_ne_univ, Fintype.card_fin]
    simp only [bdrySimplex, OMA.S_mo_290115.stdSimplex, mem_filter, mem_erase, this]
    tauto
  have hu : (univ : Finset (Fin (n + 1 + 1))) ∈ (OMA.S_mo_290115.stdSimplex (n + 1)).faces := by
    simp [OMA.S_mo_290115.stdSimplex]
  unfold eulerChar at h ⊢
  rw [← add_sum_erase _ _ hu, ← he] at h
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel, pow_succ] at h
  linarith

end OMA_Helpers

open OMA.S_mo_290115 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_290115.main := by
  refine ⟨?_, ?_, ?_, fun n => ⟨std n, bdry n⟩⟩
  · intro V _ K
    have h := local_sum K (fun k => (-1 : ℚ) ^ (k - 1) / k)
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.cast_one, div_one,
      Nat.cast_add] at h
    unfold localEuler
    rw [← h]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have : (σ.card : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (K.nonempty_mem σ hσ)).ne'
    field_simp
  · intro V _ K hK
    have h := local_sum K (fun k => if k = 1 then 1 else if k = 2 then -1 / 6 else 0)
    have hc : (2 : ℚ) * (K.faces.filter (fun e => e.card = 2)).card =
      3 * (K.faces.filter (fun e => e.card = 3)).card := by exact_mod_cast count K hK
    have hr : ∑ v ∈ vertices K, (1 - (vertDeg K v : ℚ) / 6) =
        ∑ σ ∈ K.faces, (σ.card : ℚ) *
          (if σ.card = 1 then 1 else if σ.card = 2 then -1 / 6 else 0) := by
      rw [h]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : ∑ τ ∈ link K v, (if τ.card + 1 = 1 then (1 : ℚ) else
          if τ.card + 1 = 2 then -1 / 6 else 0) =
          ∑ τ ∈ link K v, (if τ.card = 1 then (-1 / 6 : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun τ hτ => ?_
        have := Finset.card_pos.mpr (K.nonempty_mem τ (Finset.mem_filter.mp hτ).1)
        have h0 : τ.card + 1 ≠ 1 := by omega
        simp only [h0, if_false, Nat.reduceEqDiff]
      rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, if_pos rfl]
      unfold vertDeg
      ring
    rw [hr, ← sub_eq_zero]
    unfold eulerChar
    rw [← Finset.sum_sub_distrib]
    have : ∀ σ ∈ K.faces, ((-1 : ℚ) ^ (σ.card - 1) - (σ.card : ℚ) *
        (if σ.card = 1 then 1 else if σ.card = 2 then -1 / 6 else 0)) =
        (if σ.card = 3 then (1 : ℚ) else 0) - 2 / 3 * (if σ.card = 2 then (1 : ℚ) else 0) := by
      intro σ hσ
      have h1 := Finset.card_pos.mpr (K.nonempty_mem σ hσ)
      have h2 := hK.1 σ hσ
      generalize σ.card = k at *
      interval_cases k <;> norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_boole]
    linarith
  · intro V _ K L hd
    unfold eulerChar
    refine Finset.sum_union (Finset.disjoint_left.mpr fun σ h1 h2 => ?_)
    obtain ⟨x, hx⟩ := K.nonempty_mem σ h1
    exact Finset.disjoint_left.mp hd (Finset.mem_biUnion.mpr ⟨σ, h1, hx⟩)
      (Finset.mem_biUnion.mpr ⟨σ, h2, hx⟩)
