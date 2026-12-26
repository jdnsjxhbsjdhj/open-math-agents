import OMAReductions.R_Erdos340_erdos_340_R1_H2_R1

namespace OMA.R_Erdos340_erdos_340_R1_H2_R1_H2_R1
open Finset

private lemma extract_level (j N m : ℕ) (v : ℕ → ℕ) (hj : 3 ≤ j)
    (hm : 0 < m) (cap : ∀ x : ℕ, v x ≤ m)
    (energy : (4*N*m^2)^j ≤ m * (∑ x ∈ Icc 1 (2*N), v x ^ 2)^j) :
    ∃ h : ℕ, m^(j-1) ≤ h^j ∧
      N^j ≤ m * ((Icc 1 (2*N)).filter (fun x => h ≤ v x)).card^j := by
  have ex : ∃ h : ℕ, m^(j-1) ≤ h^j :=
    ⟨m, Nat.pow_le_pow_right hm (by omega)⟩
  let h := Nat.find ex
  refine ⟨h, Nat.find_spec ex, ?_⟩
  have hp : 0 < h := by
    by_contra! hz
    have a : m^(j-1) ≤ h^j := Nat.find_spec ex
    rw [show h = 0 by omega, zero_pow (by omega : j ≠ 0)] at a
    exact (pow_pos hm _).not_ge a
  let l := h-1
  have low : l^j < m^(j-1) := lt_of_not_ge (Nat.find_min ex (show l < h by unfold l; omega))
  let D := Icc 1 (2*N)
  let W := D.filter (fun x => h ≤ v x)
  let S := ∑ x ∈ D, v x ^ 2
  have total : S ≤ 2*N*(l*m) + W.card*m^2 := calc
    S ≤ ∑ x ∈ D, (l*m + if h ≤ v x then m^2 else 0) := by
      apply sum_le_sum
      intro x _
      split
      · exact (Nat.pow_le_pow_left (cap x) 2).trans (Nat.le_add_left _ _)
      · rw [add_zero, sq]
        exact Nat.mul_le_mul (by unfold l; omega) (cap x)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp [W, D]
  by_cases hn : N = 0
  · rw [hn, zero_pow (by omega : j ≠ 0)]
    exact Nat.zero_le _
  change (4*N*m^2)^j ≤ m*S^j at energy
  have heavy : 2*N*(l*m) ≤ W.card*m^2 := by
    by_contra! bad
    have small : S ≤ 4*N*(l*m) := by
      rw [show 4*N*(l*m) = 2*(2*N*(l*m)) by ring]
      omega
    apply (lt_irrefl ((4*N*m^2)^j))
    calc
      _ ≤ m*S^j := energy
      _ ≤ m*(4*N*(l*m))^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
      _ = (4*N)^j*m^j*(m*l^j) := by simp only [mul_pow]; ring
      _ < (4*N)^j*m^j*(m*m^(j-1)) := by gcongr
      _ = (4*N*m^2)^j := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j), sq, mul_pow, mul_pow]
        ring
  have big : S ≤ 4*(W.card*m^2) := by omega
  change N^j ≤ m*W.card^j
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (show 0 < 4*m^2 by positivity) j)
  calc
    _ = (4*N*m^2)^j := by rw [← mul_pow]; ring
    _ ≤ m*S^j := energy
    _ ≤ m*(4*(W.card*m^2))^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)
    _ = _ := by simp only [mul_pow]; ring

/-- For fixed c and x the Sidon property determines the sorted pair summing to x+c. -/
def H1 : Prop :=
  ∀ N x : ℕ, 
    let A := ((Set.finite_Icc 1 N).subset (show Set.range greedySidon ∩ Set.Icc 1 N ⊆
        Set.Icc 1 N from Set.inter_subset_right)).toFinset
    let v := fun x : ℕ => (((A ×ˢ A ×ˢ A).filter (fun t => t.1<t.2.1 ∧ t.2.1≤t.2.2)).filter
        (fun t => t.2.1+t.2.2-t.1=x)).card
    v x ≤ A.card

/-- Count pairs of oriented triples with equal output. The factor four provides
room to split the energy and can be absorbed by a smaller exponent loss. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let A := ((Set.finite_Icc 1 N).subset (show Set.range greedySidon ∩ Set.Icc 1 N ⊆
        Set.Icc 1 N from Set.inter_subset_right)).toFinset
    let v := fun x : ℕ => (((A ×ˢ A ×ˢ A).filter (fun t => t.1<t.2.1 ∧ t.2.1≤t.2.2)).filter
        (fun t => t.2.1+t.2.2-t.1=x)).card
    0 < A.card ∧ (4*N*A.card^2)^j ≤ A.card *
      (∑ x ∈ Icc 1 (2*N), v x ^ 2)^j

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_R1_H2_R1.H2 := by
  intro cap energy j hj
  obtain ⟨n, bound⟩ := energy j hj
  refine ⟨n, ?_⟩
  intro N hn
  obtain ⟨pos, e⟩ := bound N hn
  let A := ((Set.finite_Icc 1 N).subset (show Set.range greedySidon ∩ Set.Icc 1 N ⊆
        Set.Icc 1 N from Set.inter_subset_right)).toFinset
  let v := fun x : ℕ => (((A ×ˢ A ×ˢ A).filter (fun t => t.1<t.2.1 ∧ t.2.1≤t.2.2)).filter
        (fun t => t.2.1+t.2.2-t.1=x)).card
  exact extract_level j N A.card v hj pos (cap N) e

end OMA.R_Erdos340_erdos_340_R1_H2_R1_H2_R1
