import OMAReductions.R_Erdos495_erdos_495_R1_H2_R1

/-!
A finite grid covering criterion. For each accuracy, H2 asks for one modulus D.
The two grid coordinates matter only modulo D (adding D to p shifts a by n).
The padding by n covers the rounding error throughout each grid cell and forces
k n³ ≤ D², so the search at fixed D is finite. H1 transfers a cell certificate
to its real points. Scaling the denominator costs at most a cubic factor.

The uniform grid condition is stronger in scope: it would cover all real pairs.
-/

namespace OMA.R_Erdos495_erdos_495_R1_H2_R1_H2_R1

open OMA.R_Erdos495_erdos_495_R1

def H1 : Prop :=
  ∀ (x : ℝ) (D n : ℕ) (p a : ℤ), |D * x - p| ≤ 1 →
    (D : ℝ) * distToNearestInt (n * x) ≤ |((n : ℝ) * p - D * a)| + n

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, 0 < D ∧ ∀ p q : ℤ,
    ∃ (n : ℕ) (a b : ℤ), 0 < n ∧
      (k : ℤ) * n * (|(n : ℤ) * p - D * a| + n) *
        (|(n : ℤ) * q - D * b| + n) ≤ (D : ℤ)^2

theorem cell_bound : H1 := by
  intro x D n p a h
  calc
    _ ≤ (D : ℝ) * |(n : ℝ) * x - a| :=
      mul_le_mul_of_nonneg_left (round_le _ a) (Nat.cast_nonneg D)
    _ = |((n : ℝ) * p - D * a) + n * (D * x - p)| := by
      calc
        _ = |(D : ℝ) * (n * x - a)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
        _ = _ := by congr 1 <;> ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg n) h)

lemma scaled (x : ℝ) (L n : ℕ) :
    distToNearestInt ((↑(L * n) : ℝ) * x) ≤ L * distToNearestInt (n * x) := by
  simpa [mul_assoc, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L)] using
    dist_int_mul_le (L : ℤ) ((n : ℝ) * x)

theorem main : H1 → H2 → OMA.R_Erdos495_erdos_495_R1_H2_R1.H2 := by
  intro transfer grid α β _ _ _ _ m M hm
  let L := M + 1
  let k := m * L^3
  have hL : 0 < L := Nat.succ_pos M
  have hk : 0 < k := Nat.mul_pos hm (pow_pos hL _)
  obtain ⟨D, hD, cover⟩ := grid k hk
  let p := round ((D : ℝ) * α)
  let q := round ((D : ℝ) * β)
  obtain ⟨n, a, b, hn, cert⟩ := cover p q
  have ha := transfer α D n p a ((abs_sub_round _).trans (by norm_num))
  have hb := transfer β D n q b ((abs_sub_round _).trans (by norm_num))
  have hc : (k : ℝ) * n * (|(n : ℝ) * p - D * a| + n) *
      (|(n : ℝ) * q - D * b| + n) ≤ (D : ℝ)^2 := by exact_mod_cast cert
  have nn := distToNearestInt_nonneg ((n : ℝ) * α)
  have np := distToNearestInt_nonneg ((n : ℝ) * β)
  refine ⟨L * n, le_trans (Nat.le_succ M) (Nat.le_mul_of_pos_right L hn), ?_⟩
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (D : ℝ)^2 by positivity)
  rw [mul_one]
  calc
    _ ≤ (D : ℝ)^2 * (m * ((↑(L * n) : ℝ) * (L * distToNearestInt (n * α)) *
        (L * distToNearestInt (n * β)))) := by
      have := distToNearestInt_nonneg ((↑(L * n) : ℝ) * β)
      gcongr
      · exact scaled α L n
      · exact scaled β L n
    _ = (k : ℝ) * n * (D * distToNearestInt (n * α)) *
        (D * distToNearestInt (n * β)) := by
      unfold k
      push_cast
      ring
    _ ≤ _ := by
      apply le_trans _ hc
      gcongr

end OMA.R_Erdos495_erdos_495_R1_H2_R1_H2_R1
