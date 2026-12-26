import OMAReductions.R_Erdos1159_erdos_1159_R2

namespace OMA.R_Erdos1159_erdos_1159_R2_H1_R1
open Configuration Finset
open scoped Classical

/-- One round of partial covering. The integer gain r can be as small
as the rounded d-th root of the order. Only the requested lines count
towards coverage, but the load bound applies everywhere. -/
def H1 : Prop :=
  ∃ K d N : ℕ, ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L], N ≤ ProjectivePlane.order P L →
    ∃ r : ℕ, ProjectivePlane.order P L ≤ r^d ∧
      ∀ D : Finset L, ProjectivePlane.order P L < D.card^2 →
        ∃ Y : Finset P, (∀ l : L, (Y.filter (· ∈ l)).card ≤ K) ∧
          (D.filter (fun l => (Y.filter (· ∈ l)).card = 0)).card * r ≤ D.card

/-- Sparse completion by an arc. Greedily choose one point per line,
avoiding intersections with the other requested lines and all secants
of previously chosen points. For m requests at most m-1 + choose (m-1) 2
points are excluded at a step. -/
def H2 : Prop :=
  ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    (D : Finset L), D.card^2 ≤ ProjectivePlane.order P L →
      ∃ B : Finset P, (∀ l : L, (B.filter (· ∈ l)).card ≤ 2) ∧
        ∀ l ∈ D, 0 < (B.filter (· ∈ l)).card

theorem main : H1 → H2 → OMA.R_Erdos1159_erdos_1159_R2.H1 := by
  classical
  rintro ⟨K,d,N,step⟩ finish
  refine ⟨3*d*K+2, 0, 0, max N 3, ?_⟩
  intro P L _ _ _ _ h
  let q := ProjectivePlane.order P L
  obtain ⟨r,hr,round⟩ := step P L ((le_max_left ..).trans h)
  have hq : 3 ≤ q := (le_max_right ..).trans h
  have cover : ∀ (n : ℕ) (D : Finset L), D.card ≤ r^n →
      ∃ X : Finset P, (∀ l : L, (X.filter (· ∈ l)).card ≤ n*K+2) ∧
        ∀ l ∈ D, 0 < (X.filter (· ∈ l)).card := by
    intro n
    induction n with
    | zero =>
      intro D hd
      simp only [pow_zero] at hd
      rw [zero_mul, zero_add]
      exact finish P L D ((Nat.pow_le_pow_left hd 2).trans (by simpa [q] using
        (show 1 ≤ q by omega)))
    | succ n ih =>
      intro D hd
      by_cases small : D.card^2 ≤ q
      · obtain ⟨B,cap,hit⟩ := finish P L D small
        exact ⟨B, fun l => (cap l).trans (Nat.le_add_left ..), hit⟩
      obtain ⟨Y,cap,shrink⟩ := round D (lt_of_not_ge small)
      let E := D.filter (fun l => (Y.filter (· ∈ l)).card = 0)
      have he : E.card ≤ r^n := by
        rw [pow_succ] at hd
        by_contra! bad
        have pos : 0 < D.card := Nat.pos_of_ne_zero (by
          intro z
          simp [z] at small)
        have rp : 0 < r := Nat.pos_of_ne_zero (by
          intro z
          rw [z,mul_zero] at hd
          omega)
        exact (Nat.mul_lt_mul_of_pos_right bad rp).not_ge (shrink.trans hd)
      obtain ⟨X,bound,hit⟩ := ih E he
      refine ⟨Y ∪ X, ?_, ?_⟩
      · intro l
        rw [filter_union, Nat.succ_mul]
        exact (card_union_le ..).trans ((Nat.add_le_add (cap l) (bound l)).trans (by omega))
      · intro l hl
        rw [filter_union]
        by_cases z : (Y.filter (· ∈ l)).card = 0
        · exact (hit l (mem_filter.mpr ⟨hl,z⟩)).trans_le (card_le_card subset_union_right)
        exact (Nat.pos_of_ne_zero z).trans_le (card_le_card subset_union_left)
  have size : (univ : Finset L).card ≤ r^(3*d) := by
    rw [card_univ, ProjectivePlane.card_lines P L, mul_comm 3 d, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left hr 3)
    change q^2 + q + 1 ≤ q^3
    nlinarith [Nat.mul_le_mul_right (q^2) hq]
  obtain ⟨X,cap,hit⟩ := cover (3*d) univ size
  refine ⟨X,cap,?_⟩
  have empty : (univ.filter (fun l : L => (X.filter (· ∈ l)).card = 0)) = ∅ :=
    filter_eq_empty_iff.mpr fun l hl => (hit l hl).ne'
  rw [empty]
  simp

end OMA.R_Erdos1159_erdos_1159_R2_H1_R1
