import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1

/-!
H1 is elementary packing. Translate the surviving values by 0, q, ..., (r-1)q.
The translates are disjoint and fit in [c,3c).
H2 only counts copies of the four values x, x+j, x+2dj, x+2dj+j
with each of the two indicated pairs consecutive. The separation d is fixed
before the density parameter. Delete the left endpoints of these copies for
finitely many separations to obtain the packing condition.
-/
namespace OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (k c q r : ℕ) (a : Fin k → ℤ) (S : Finset (Fin k)),
    Function.Injective a → 0 < q → r * q ≤ c →
    (∀ i ∈ S, (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ)) →
    (∀ i ∈ S, ∀ l ∈ S, ∀ d : ℕ, 1 ≤ d → d ≤ r →
      a l ≠ a i + (d : ℤ) * q) →
    r * S.card ≤ 2 * c

def H2 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, 1 ≤ n →
    ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    let S := univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))
    n * (S.filter (fun i => ∃ l ∈ S, a l = a i + (d : ℤ) * ↑(2 * j))).card ≤ c

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H2 := by
  intro pack pairs j hj m hm
  let r := 4 * m
  let q := 2 * j
  have hr : 0 < r := by unfold r; omega
  have hq : 0 < q := by unfold q; omega
  choose C hC using fun d : ℕ => pairs j hj (d+1) (by omega) (r*r) (Nat.mul_pos hr hr)
  refine ⟨max (r*q) ((range r).sup C), ?_⟩
  intro c hc k a ha hs
  let S := univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))
  let B := fun d : ℕ => S.filter (fun i => ∃ l ∈ S, a l = a i + ↑(d+1) * (q : ℤ))
  let U := (range r).biUnion B
  have hU : r * U.card ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [← mul_assoc]
    calc
      _ ≤ r*r * ∑ d ∈ range r, (B d).card :=
        Nat.mul_le_mul_left _ (card_biUnion_le)
      _ = ∑ d ∈ range r, r*r * (B d).card := mul_sum _ _ _
      _ ≤ ∑ _d ∈ range r, c := by
        apply sum_le_sum
        intro d hd
        exact hC d c ((le_sup hd).trans (le_max_right _ _ |>.trans hc)) k a ha hs
      _ = r*c := by simp
  have hT : r * (S \ U).card ≤ 2*c := by
    apply pack k c q r a _ ha.injective hq ((le_max_left _ _).trans hc)
    · intro i hi
      obtain ⟨_, h, h', _⟩ := mem_filter.mp (mem_sdiff.mp hi).1
      exact ⟨h,h'⟩
    · intro i hi l hl d hd hdr he
      apply (mem_sdiff.mp hi).2
      refine mem_biUnion.mpr ⟨d-1, mem_range.mpr (by omega), mem_filter.mpr
        ⟨(mem_sdiff.mp hi).1, l, (mem_sdiff.mp hl).1, ?_⟩⟩
      rwa [Nat.sub_add_cancel hd]
  have hcard : S.card ≤ (S \ U).card + U.card := by
    exact (card_le_card (show S ⊆ (S \ U) ∪ U by intro i hi; simp [hi])).trans
      (card_union_le _ _)
  have h := Nat.mul_le_mul_left r hcard
  rw [mul_add] at h
  change m * S.card ≤ c
  have bound : r * S.card ≤ 3*c := by omega
  rw [show r = 4*m from rfl, mul_assoc] at bound
  omega

end OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1_H2_R1
