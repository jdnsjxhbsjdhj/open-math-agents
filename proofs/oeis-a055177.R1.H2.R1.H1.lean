import OMAReductions.R_oeis_a055177_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
-- Uses the parent reduction's unique_labels lemma and its description of
-- the two roles in a segment (@Qwert-ly, cf. oeis-a055171.R1).
namespace InventoryCrossings
open OMA.S_oeis_a055177 OMA.R_oeis_a055177_R1_H2_R1 Finset

def C (t : ℕ) := (stage t).count
def D (t : ℕ) := (stage t).toFinset

lemma increment (t x : ℕ) :
    C (t+1) x = C t x + (if x ∈ D t then 1 else 0) + #{y ∈ D t | C t y = x} := by
  have : (stage t).eraseDups.toFinset = D t := List.toFinset.ext fun _ => List.mem_eraseDups
  simp only [C, stage, List.count_append, nextSegment, List.count_flatMap,
    ← List.sum_toFinset _ (unique_labels _), this]
  simp [List.count_cons, sum_add_distrib]
  ring!

lemma dm {s t : ℕ} (h : s ≤ t) : D s ⊆ D t := fun _ hx =>
  List.mem_toFinset.2 (OMA.R_oeis_a055177_R1.stage_mono h (List.mem_toFinset.1 hx))

/-- The mass already paid out at height x is bounded by the number of
labels that have crossed x. No emitter can visit that height twice. -/
lemma crossings (t x : ℕ) : C t x ≤ t + 1 + #{y ∈ D t | x < C t y} := by
  induction t with
  | zero => exact List.count_le_length.trans (Nat.le_add_right ..)
  | succ t ih =>
    have := card_le_card (s := {y ∈ D t | x < C t y ∨ C t y = x})
      (t := {y ∈ D (t+1) | x < C (t+1) y}) fun y hy => by
        obtain ⟨h, g⟩ := mem_filter.1 hy
        rw [mem_filter, increment, if_pos h]
        exact ⟨dm t.le_succ h, by omega⟩
    rw [filter_or, card_union_of_disjoint] at this
    · rw [increment]
      split <;> omega
    · exact disjoint_filter.2 fun _ _ h => h.ne'

lemma cm {s t : ℕ} (h : s ≤ t) (x : ℕ) : C s x ≤ C t x :=
  monotone_nat_of_le_succ (f := (C · x)) (fun _ => by rw [increment]; omega) h

lemma rough (t x : ℕ) : C t x ≤ t + 1 + #(D t) :=
  (crossings t x).trans (Nat.add_le_add_left (card_filter_le ..) _)

/-- Count the two roles separately over an arbitrary set V. Each value
emitted into V comes from a label whose own count has reached K by u. -/
lemma flow (u K : ℕ) (V : Finset ℕ) (hv : ∀ x ∈ V, K ≤ x) (s h : ℕ) (hu : s+h ≤ u) :
    ∑ x ∈ V, C (s+h) x ≤ ∑ x ∈ V, C s x + h * (#V + #{y ∈ D u | K ≤ C u y}) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have := card_le_card (s := {y ∈ D (s+h) | C (s+h) y ∈ V}) (t := {y ∈ D u | K ≤ C u y})
      fun y hy => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨dm (by omega) h1, (hv _ h2).trans (cm (by omega) y)⟩
    have := ih (by omega)
    have := card_filter_le V (· ∈ D (s+h))
    rw [← add_assoc, add_one_mul]
    simp only [increment, sum_add_distrib, sum_boole, sum_card_fiberwise_eq_card_filter,
      Nat.cast_id]
    omega

lemma big_emitters (u K : ℕ) : K * #{y ∈ D u | K ≤ C u y} ≤ 1 + 2 * u * #(D u) := by
  have := flow u 0 (D u) (by simp) 0 u (by omega)
  have := card_nsmul_le_sum {y ∈ D u | K ≤ C u y} (C u) K fun x hx => (mem_filter.1 hx).2
  have := sum_le_sum_of_subset (f := C u) (filter_subset (K ≤ C u ·) (D u))
  have : ∑ x ∈ D u, C 0 x ≤ 1 := by
    simp [C, D, stage, List.count_cons]
    split <;> simp
  simp only [zero_add, Nat.zero_le, filter_true, smul_eq_mul] at *
  nlinarith

lemma large_labels (s L K : ℕ) (hL : 0 < L) (hk : 3 < K) (hK : s + 1 + #(D s) < K) :
    let u := s+L
    let B := {y ∈ D u | K ≤ y ∧ 3*L < C u y}
    2 * #B ≤ #{y ∈ D u | K ≤ C u y} := by
  intro u B
  have : ∑ x ∈ B, C s x = 0 := sum_eq_zero fun x hx => by
    have := (mem_filter.1 hx).2.1
    by_contra hn
    rcases origin (List.count_pos_iff.1 (Nat.pos_of_ne_zero hn)) with e | ⟨j, hj, y, -, e⟩
    · omega
    have := (cm hj.le y).trans (rough s y)
    change C j y = x at e
    omega
  have := (card_nsmul_le_sum B (C u) (3*L) fun x hx => (mem_filter.1 hx).2.2.le).trans
    (flow u K B (fun x hx => (mem_filter.1 hx).2.1) s L le_rfl)
  rw [smul_eq_mul] at this
  apply Nat.le_of_mul_le_mul_left _ hL
  nlinarith

/-- Outside a short initial interval, a new label can only be created
by one of the first 3L labels in one of L rounds. -/
lemma cover (s L K : ℕ) (hK : s + 1 + #(D s) < K) :
    let u := s+L
    let B := {y ∈ D u | K ≤ y ∧ 3*L < C u y}; #(D u) ≤ K + u + 2 + #B + L * (3*L) := by
  intro u B
  have : D u ⊆ range (K + u + 2 + #B) ∪
      (range L ×ˢ range (3*L)).image fun p => C (s+p.1) p.2 := by
    intro z hz
    by_cases small : z < K + u + 2 + #B
    · exact mem_union_left _ (mem_range.2 small)
    rcases origin (List.mem_toFinset.1 hz) with e | ⟨j, hj, x, -, e⟩
    · omega
    change C j x = z at e
    have hsj : s ≤ j := by
      by_contra! h
      have := (cm h.le x).trans (rough s x)
      omega
    have hx : x < 3*L := by
      by_contra! h
      have hc := (card_le_card (s := {y ∈ D u | x < C u y}) (t := range K ∪ B) fun y hy =>
        mem_union.2 ((lt_or_ge y K).imp mem_range.2 fun g =>
          mem_filter.2 ⟨(mem_filter.1 hy).1, g, h.trans_lt (mem_filter.1 hy).2⟩)).trans
        (card_union_le _ _)
      have := (cm hj.le x).trans (crossings u x)
      rw [card_range] at hc
      omega
    refine mem_union_right _ (mem_image.2 ⟨(j-s, x), mem_product.2
      ⟨mem_range.2 (by dsimp [u] at hj; omega), mem_range.2 hx⟩, ?_⟩)
    simpa only [Nat.add_sub_of_le hsj] using e
  have := (card_le_card this).trans (card_union_le _ _)
  rw [card_range] at this
  exact this.trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)

lemma feedback (T K L u b d e : ℕ) (ht : 1 ≤ T) (hk : 4*T ≤ K) (hu : u ≤ T) (hl : L^2 = T)
    (hd : d ≤ K + u + 2 + b + L * (3*L)) (h2 : 2 * b ≤ e) (hm : K * e ≤ 1 + 2 * u * d) :
    d ≤ K + 10*T := by
  have : L * (3*L) = 3*T := by rw [← hl]; ring
  have : b ≤ 4*T := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left K h.le, Nat.mul_le_mul_right b hk,
      Nat.mul_le_mul_left T hk, Nat.mul_le_mul_left (2*T) (by omega : d ≤ K + 6*T + b),
      Nat.mul_le_mul_left K h2, hm, Nat.mul_le_mul_right d hu, Nat.mul_le_mul ht ht]
  omega

lemma block (T s L : ℕ) (ht : 1 ≤ T) (hl : 0 < L) (hu : s+L ≤ T) (he : L^2 = T) :
    #(D (s+L)) ≤ #(D s) + 14*T := by
  obtain ⟨K, hK⟩ : ∃ K, K = #(D s) + 4*T := ⟨_, rfl⟩
  have := feedback T K L (s+L) _ _ _ ht (by omega) hu he (cover s L K (by omega))
    (large_labels s L K hl (by omega) (by omega)) (big_emitters (s+L) K)
  omega

theorem bound (L : ℕ) (hl : 0 < L) (x : ℕ) : C (L^2) x ≤ 20*L^3 := by
  have h (i : ℕ) (hi : i ≤ L) : #(D (i*L)) ≤ 1 + i*(14*L^2) := by
    induction i with
    | zero => simp [D, stage]
    | succ i ih =>
      rw [add_one_mul]
      linarith [ih (by omega), block (L^2) (i*L) L (pow_pos hl 2) hl (by nlinarith) rfl]
  rw [sq]
  nlinarith [h L le_rfl, rough (L*L) x, Nat.mul_le_mul_left (L*L) hl, pow_pos hl 2]

end InventoryCrossings

theorem OMA.solution : OMA.R_oeis_a055177_R1_H2_R1.H1 :=
  InventoryCrossings.bound
