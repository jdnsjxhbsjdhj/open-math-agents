import OMAReductions.R_Erdos396_erdos_396_R11_H2_R3_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R3_H2_R1.H1 := by
  intro B X hB
  obtain ⟨n, hn⟩ : ∃ n : ℕ, X ≤ B + n := ⟨X, by omega⟩
  induction n generalizing B with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    intro a ha hx d hd hdiv
    have h := Nat.le_of_dvd ha hdiv
    nlinarith
  | succ n ih =>
    let D := B + 1
    have hD : 0 < D := by unfold D; omega
    obtain ⟨T, ht, cover⟩ := ih D hD (by unfold D; omega)
    let q := X / D^2
    let U := (Icc 1 q).image (fun i => D^2 * i)
    refine ⟨T ∪ U, ?_, ?_⟩
    · have hu : U.card ≤ q := by
        apply card_image_le.trans
        simp
      apply (card_union_le T U).trans
      apply (Nat.add_le_add ht hu).trans
      -- Each new multiple fits in the drop between consecutive quotients.
      have hq : q * D ≤ X / D := by
        apply (Nat.le_div_iff_mul_le hD).mpr
        rw [mul_assoc, ← sq]
        exact Nat.div_mul_le_self _ _
      apply (Nat.le_div_iff_mul_le hB).mpr
      calc
        _ = X / D * D + q * D - X / D - q := by
          unfold D
          rw [add_mul, mul_add, mul_add]
          simp only [mul_one]
          omega
        _ ≤ X / D * D := by omega
        _ ≤ X := Nat.div_mul_le_self _ _
    · intro a ha hx d hd hdiv
      by_cases he : D < d
      · exact mem_union_left _ (cover a ha hx d he hdiv)
      have heq : d = D := by unfold D at *; omega
      subst d
      obtain ⟨i, rfl⟩ := hdiv
      refine mem_union_right _ (mem_image.mpr ⟨i, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩)
      · by_contra! hi
        simp [show i = 0 by omega] at ha
      · exact (Nat.le_div_iff_mul_le (by positivity : 0 < D^2)).mpr
          (by rwa [mul_comm])
