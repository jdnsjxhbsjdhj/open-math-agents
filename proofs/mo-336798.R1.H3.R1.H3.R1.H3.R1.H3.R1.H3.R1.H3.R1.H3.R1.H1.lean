import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma frame_potential_eq {n d q : ℕ} (u : Fin n → Fin d → ℝ)
    (hq : 2 ≤ q)
    (hn : n = (q + 1) * (q ^ 3 + 1))
    (hd : d = q * (q ^ 2 - q + 1))
    (hframe : ∀ i j : Fin d,
      ∑ x : Fin n, u x i * u x j =
        if i = j then (q : ℝ) * ((q : ℝ) + 1) ^ 2 else 0) :
    ∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2 =
      (n : ℝ) * (q : ℝ) ^ 3 * ((q : ℝ) + 1) ^ 2 := by
  have hsq : ∀ x y : Fin n,
      (∑ i : Fin d, u x i * u y i) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (u x i * u x j) * (u y i * u y j) := by
    intro x y
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum :
      ∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d,
          (∑ x : Fin n, u x i * u x j) * (∑ y : Fin n, u y i * u y j) := by
    calc
      ∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2
          = ∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin d, ∑ j : Fin d,
              (u x i * u x j) * (u y i * u y j) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hsq x y
      _ = ∑ x : Fin n, ∑ i : Fin d, ∑ y : Fin n, ∑ j : Fin d,
              (u x i * u x j) * (u y i * u y j) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : Fin d, ∑ x : Fin n, ∑ y : Fin n, ∑ j : Fin d,
              (u x i * u x j) * (u y i * u y j) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin d, ∑ x : Fin n, ∑ j : Fin d, ∑ y : Fin n,
              (u x i * u x j) * (u y i * u y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ x : Fin n, ∑ y : Fin n,
              (u x i * u x j) * (u y i * u y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d,
              (∑ x : Fin n, u x i * u x j) * (∑ y : Fin n, u y i * u y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul_sum]
  have heval :
      ∑ i : Fin d, ∑ j : Fin d,
          (∑ x : Fin n, u x i * u x j) * (∑ y : Fin n, u y i * u y j) =
        (d : ℝ) * ((q : ℝ) * ((q : ℝ) + 1) ^ 2) ^ 2 := by
    have h1 : ∀ i j : Fin d,
        (∑ x : Fin n, u x i * u x j) * (∑ y : Fin n, u y i * u y j) =
          if j = i then ((q : ℝ) * ((q : ℝ) + 1) ^ 2) ^ 2 else 0 := by
      intro i j
      rw [hframe i j]
      by_cases hij : i = j
      · subst hij
        simp [sq]
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    calc
      ∑ i : Fin d, ∑ j : Fin d,
          (∑ x : Fin n, u x i * u x j) * (∑ y : Fin n, u y i * u y j)
          = ∑ i : Fin d, ∑ j : Fin d,
              if j = i then ((q : ℝ) * ((q : ℝ) + 1) ^ 2) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
      _ = ∑ _i : Fin d, ((q : ℝ) * ((q : ℝ) + 1) ^ 2) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = (d : ℝ) * ((q : ℝ) * ((q : ℝ) + 1) ^ 2) ^ 2 := by
            simp [nsmul_eq_mul]
  have hq_le : q ≤ q ^ 2 := by nlinarith
  have hd_cast : (d : ℝ) = (q : ℝ) * ((q : ℝ) ^ 2 - (q : ℝ) + 1) := by
    rw [hd, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hq_le, Nat.cast_pow, Nat.cast_one]
  have hn_cast : (n : ℝ) = ((q : ℝ) + 1) * ((q : ℝ) ^ 3 + 1) := by
    rw [hn, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  rw [hsum, heval, hd_cast, hn_cast]
  ring

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n d q u hq hn hd hnorm hip hframe hasym
  refine ⟨hq, hn, hd, hnorm, hip, ?_, ?_⟩
  · exact le_of_eq (OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.frame_potential_eq u hq hn hd hframe)
  · intro σ hσ
    refine hasym σ (fun x y => ?_)
    rw [hσ x y]
