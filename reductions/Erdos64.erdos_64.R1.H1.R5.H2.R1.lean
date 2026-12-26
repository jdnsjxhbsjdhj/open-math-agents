import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5

namespace OMA.R_Erdos64_erdos_64_R1_H1_R5_H2_R1
open SimpleGraph
open scoped Classical

/-- Restrict to S, optionally retaining only edges crossing the colour classes.
The inclusion preserves simple cycles and the degree counts retained neighbours. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (S A : Finset V) (b : Bool),
    ¬ (∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k) →
    ∃ (L : SimpleGraph S) (_ : DecidableRel L.Adj),
      (∀ x : S, L.degree x = (((G.neighborFinset x.val) ∩ S).filter
        (fun y => b = false ∨ ¬ (x.val ∈ A ↔ y ∈ A))).card) ∧
      (b = true → ∀ x y : S, L.Adj x y → ¬ (x.val ∈ A ↔ y.val ∈ A)) ∧
      ¬ (∃ (k : ℕ) (v : S) (w : L.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k)

/-- A subcubic piece with at most three missing incidences admits
a cubic counterexample of order at most one more than its own. -/
def H2 : Prop :=
  ∀ (W : Type) (L : SimpleGraph W) [Fintype W] [DecidableRel L.Adj],
    2 ≤ Fintype.card W → (∀ x, L.degree x ≤ 3) →
    (∑ x, (3 - L.degree x)) ≤ 3 →
    ¬ (∃ (k : ℕ) (v : W) (w : L.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k) →
    ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (_ : DecidableRel K.Adj),
      m ≤ Fintype.card W + 1 ∧ Nonempty (Fin m) ∧ (∀ v, K.degree v = 3) ∧
      ¬ (∃ (k : ℕ) (v : Fin m) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k)

/-- Bipartite subcubic pieces with a saturated side and imbalance at most two. -/
def H3 : Prop :=
  ∀ (W : Type) (L : SimpleGraph W) [Fintype W] [DecidableRel L.Adj] (B : Finset W),
    2 ≤ B.card → Fintype.card W ≤ 2 * B.card + 2 →
    (∀ x y, L.Adj x y → ¬ (x ∈ B ↔ y ∈ B)) →
    (∀ x, L.degree x ≤ 3) → (∀ x ∈ B, L.degree x = 3) →
    ¬ (∃ (k : ℕ) (v : W) (w : L.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k) →
    ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (_ : DecidableRel K.Adj),
      m < Fintype.card W ∧ Nonempty (Fin m) ∧ (∀ v, K.degree v = 3) ∧
      ¬ (∃ (k : ℕ) (v : Fin m) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k)

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1_H1_R5.H2 := by
  classical
  intro restrict piece bip V G _ _ _ cubic sparse bad
  have deg (x : V) : (G.neighborFinset x).card = 3 := by
    rw [card_neighborFinset_eq_degree, cubic]
  rcases sparse with ⟨S,lo,hi,cut⟩ | ⟨I,T,lo,ind,nb,small⟩
  · obtain ⟨L,dL,dl,_,avoid⟩ := restrict V G S ∅ false bad
    simp only [true_or, Finset.filter_true] at dl
    have bound (x : S) : L.degree x ≤ 3 := by
      rw [dl, ← deg x.val]
      exact Finset.card_le_card Finset.inter_subset_left
    have loss (x : S) : 3 - L.degree x = (G.neighborFinset x.val \ S).card := by
      rw [dl, Finset.card_sdiff, deg, Finset.inter_comm]
    have total : (∑ x, (3 - L.degree x)) ≤ 3 := by
      simp_rw [loss]
      rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun u => (G.neighborFinset u \ S).card)]
      exact cut
    obtain ⟨m,K,dK,hm,rest⟩ := piece S L (by simpa using lo) bound total avoid
    rw [Fintype.card_coe] at hm
    exact ⟨m,K,dK,by omega,rest⟩
  · let S := I ∪ T
    obtain ⟨L,dL,dl,cross,avoid⟩ := restrict V G S I true bad
    let B := Finset.univ.filter (fun x : S => x.val ∈ I)
    have mem (x : S) : x ∈ B ↔ x.val ∈ I := by simp [B]
    have count : B.card = I.card := by
      apply Finset.card_bij (fun x _ => x.val)
      · exact fun x hx => (mem x).mp hx
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro y hy
        let x : S := ⟨y, Finset.mem_union.mpr (Or.inl hy)⟩
        exact ⟨x,(mem x).mpr hy,rfl⟩
    have size : Fintype.card S ≤ 2 * B.card + 2 := by
      rw [Fintype.card_coe, count]
      exact (Finset.card_union_le I T).trans (by omega)
    have bound (x : S) : L.degree x ≤ 3 := by
      rw [dl, ← deg x.val]
      exact Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
    have full (x : S) (hx : x ∈ B) : L.degree x = 3 := by
      apply le_antisymm (bound x)
      rw [dl, ← deg x.val]
      apply Finset.card_le_card
      intro y hy
      have h := (G.mem_neighborFinset _ _).mp hy
      have xi := (mem x).mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hy,
        Finset.mem_union.mpr (Or.inr (nb _ xi y h))⟩,
        Or.inr (fun e => ind _ xi y (e.mp xi) h)⟩
    obtain ⟨m,K,dK,hm,rest⟩ := bip S L B (by omega) size
      (fun x y h e => cross rfl x y h ((mem x).symm.trans (e.trans (mem y)))) bound full avoid
    rw [Fintype.card_coe] at hm
    exact ⟨m,K,dK,hm.trans_le (Finset.card_le_univ S),rest⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R5_H2_R1
