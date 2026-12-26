import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open scoped Classical

lemma welch_gram_idempotent
    {n d q : ℕ} (u : Fin n → Fin d → ℝ)
    (hq : 2 ≤ q)
    (hn : n = (q + 1) * (q ^ 3 + 1))
    (hd : d = q * (q ^ 2 - q + 1))
    (hnorm : ∀ x : Fin n, ∑ i : Fin d, u x i ^ 2 = (q : ℝ) ^ 2)
    (hip : ∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, u x i * u y i = (1 : ℝ)) ∨
      (∑ i : Fin d, u x i * u y i = -(q : ℝ)))
    (hwelch : ∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2 ≤
      (n : ℝ) * (q : ℝ) ^ 3 * ((q : ℝ) + 1) ^ 2)
    (hasym : ∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, ∑ i : Fin d, u (σ x) i * u (σ y) i = ∑ i : Fin d, u x i * u y i) →
      ∀ x : Fin n, σ x = x) :
    ∃ B : Fin n → Fin n → ℤ,
      2 ≤ q ∧
      n = (q + 1) * (q ^ 3 + 1) ∧
      (∀ x : Fin n, B x x = (q : ℤ) ^ 2) ∧
      (∀ x y : Fin n, x ≠ y → B x y = 1 ∨ B x y = -(q : ℤ)) ∧
      (∀ x y : Fin n, B x y = B y x) ∧
      (∀ x y : Fin n,
        ∑ v : Fin n, B x v * B v y = (q : ℤ) * ((q : ℤ) + 1) ^ 2 * B x y) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, B (σ x) (σ y) = B x y) → ∀ x : Fin n, σ x = x) := by
  let M : Fin d → Fin d → ℝ := fun i j => ∑ x : Fin n, u x i * u x j
  let c : ℝ := (q : ℝ) * ((q : ℝ) + 1) ^ 2
  have hq_le : q ≤ q ^ 2 := by nlinarith
  have hd_cast : (d : ℝ) = (q : ℝ) * ((q : ℝ) ^ 2 - (q : ℝ) + 1) := by
    rw [hd]
    push_cast [Nat.cast_sub hq_le]
    ring
  have hn_cast : (n : ℝ) = ((q : ℝ) + 1) * ((q : ℝ) ^ 3 + 1) := by
    rw [hn]
    push_cast
    ring
  have hdc : (d : ℝ) * c = (n : ℝ) * (q : ℝ) ^ 2 := by
    dsimp only [c]
    rw [hd_cast, hn_cast]
    ring
  have hM_diag : ∑ i : Fin d, M i i = (n : ℝ) * (q : ℝ) ^ 2 := by
    dsimp only [M]
    rw [Finset.sum_comm]
    have h1 : ∀ x : Fin n, ∑ i : Fin d, u x i * u x i = (q : ℝ) ^ 2 := by
      intro x
      simpa only [sq] using hnorm x
    simp [h1]
  have hM_sq : ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 =
      ∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2 := by
    calc
      ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2
          = ∑ i : Fin d, ∑ j : Fin d, ∑ x : Fin n, ∑ y : Fin n,
              (u x i * u y i) * (u x j * u y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            dsimp only [M]
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin d, ∑ j : Fin d,
              (u x i * u y i) * (u x j * u y j) := by
            trans ∑ i : Fin d, ∑ x : Fin n, ∑ y : Fin n, ∑ j : Fin d,
              (u x i * u y i) * (u x j * u y j)
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  have hsos_eq :
      ∑ i : Fin d, ∑ j : Fin d, (M i j - if i = j then c else 0) ^ 2 =
        (∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2) -
          (n : ℝ) * (q : ℝ) ^ 3 * ((q : ℝ) + 1) ^ 2 := by
    have hexp :
        ∑ i : Fin d, ∑ j : Fin d, (M i j - if i = j then c else 0) ^ 2 =
          (∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2) -
          2 * c * (∑ i : Fin d, M i i) +
          (d : ℝ) * c ^ 2 := by
      have hsub : ∀ i j : Fin d,
          (M i j - if i = j then c else 0) ^ 2 =
            (M i j) ^ 2 - 2 * c * (if i = j then M i j else 0) +
            (if i = j then c ^ 2 else 0) := by
        intro i j
        split_ifs <;> ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq, Finset.mem_univ]
      simp [Finset.sum_const]
    rw [hexp, hM_sq, hM_diag]
    have hdc2 : (d : ℝ) * c ^ 2 = (n : ℝ) * (q : ℝ) ^ 3 * ((q : ℝ) + 1) ^ 2 := by
      calc (d : ℝ) * c ^ 2 = ((d : ℝ) * c) * c := by ring
        _ = (n : ℝ) * (q : ℝ) ^ 2 * c := by rw [hdc]
        _ = (n : ℝ) * (q : ℝ) ^ 3 * ((q : ℝ) + 1) ^ 2 := by dsimp only [c]; ring
    have h2c : 2 * c * ((n : ℝ) * (q : ℝ) ^ 2) =
        2 * ((n : ℝ) * (q : ℝ) ^ 3 * ((q : ℝ) + 1) ^ 2) := by
      dsimp only [c]; ring
    linarith
  have hsos_zero : ∑ i : Fin d, ∑ j : Fin d, (M i j - if i = j then c else 0) ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (M i j - if i = j then c else 0) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  have hM_eq : ∀ i j : Fin d, M i j = if i = j then c else 0 := by
    intro i j
    have hi : ∑ j' : Fin d, (M i j' - if i = j' then c else 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg _).mp hsos_zero i (Finset.mem_univ i)
    have hij : (M i j - if i = j then c else 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
  let B : Fin n → Fin n → ℤ := fun x y =>
    if x = y then (q : ℤ) ^ 2
    else if ∑ i : Fin d, u x i * u y i = (1 : ℝ) then 1
    else -(q : ℤ)
  have hB_cast : ∀ x y : Fin n, (B x y : ℝ) = ∑ i : Fin d, u x i * u y i := by
    intro x y
    dsimp only [B]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      push_cast
      symm
      simpa only [sq] using hnorm x
    · rw [if_neg hxy]
      rcases hip x y hxy with h1 | hq'
      · simp [h1]
      · have hne1 : -(q : ℝ) ≠ (1 : ℝ) := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith
        rw [if_neg (by rw [hq']; exact hne1)]
        simp [hq']
  refine ⟨B, hq, hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [B]
  · intro x y hxy
    dsimp only [B]
    rw [if_neg hxy]
    split_ifs <;> simp
  · intro x y
    apply Int.cast_injective (α := ℝ)
    rw [hB_cast x y, hB_cast y x]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro x y
    apply Int.cast_injective (α := ℝ)
    push_cast
    simp_rw [hB_cast]
    calc
      ∑ v : Fin n, (∑ i : Fin d, u x i * u v i) * (∑ j : Fin d, u v j * u y j)
          = ∑ v : Fin n, ∑ i : Fin d, ∑ j : Fin d, (u x i * u y j) * (u v i * u v j) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin d, ∑ j : Fin d, (u x i * u y j) * M i j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ i : Fin d, ∑ j : Fin d, (u x i * u y j) * (if i = j then c else 0) := by
            simp_rw [hM_eq]
      _ = ∑ i : Fin d, (u x i * u y i) * c := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = (q : ℝ) * ((q : ℝ) + 1) ^ 2 * ∑ i : Fin d, u x i * u y i := by
            rw [← Finset.sum_mul]
            dsimp only [c]
            ring
  · intro σ hσ x
    apply hasym σ _ x
    intro a b
    rw [← hB_cast, ← hB_cast, hσ a b]

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n d q u hq hn hd hnorm hip hwelch hasym
  exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.welch_gram_idempotent
    u hq hn hd hnorm hip hwelch hasym
