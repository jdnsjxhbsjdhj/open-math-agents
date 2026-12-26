import OMAReductions.R_Erdos364_erdos_364_variants_strong_R3_H1_R1

namespace OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1_H2_R1

/-- Uniqueness of the squarefree part, by parity of prime valuations. -/
def H1 : Prop :=
  ∀ a b x y : ℕ, Squarefree a → Squarefree b → 0 < x → 0 < y →
    a * x ^ 2 = b * y ^ 2 → a = b

/-- Uniform square divisor estimate for a separable quartic
(X² + u)(X² + v), with distinct nonzero shifts of magnitude at most h.
A and B encode the two positive factor values at q. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ q h A B D : ℕ, 2 ≤ h → 0 < q → 0 < A → 0 < B →
    A ≠ q ^ 2 → B ≠ q ^ 2 → A ≠ B →
    Nat.dist A (q ^ 2) ≤ h → Nat.dist B (q ^ 2) ≤ h →
    D ^ 2 ∣ A * B → D ^ 6 ≤ h ^ k * q ^ 7

section Proof

private theorem large_factor {s v q h : ℕ} (hv : 0 < v) (hh : 2 * h ≤ q ^ 2)
    (hc : Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) ≤ h) :
    q ^ 2 ≤ 2 * (s * v) ^ 3 := by
  have he : s ^ 3 * v ^ 2 ≤ (s * v) ^ 3 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv (by decide))
  unfold Nat.dist at hc
  omega

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1.H2 := by
  rintro uniq ⟨k, bound⟩
  refine ⟨(k + 4) * 2, ?_⟩
  intro q h s t v w hh hq hs ht sf tf hst hv hw cs ct
  exfalso
  have hbase : 2 * h ≤ h ^ (k + 4) := by
    calc
      _ ≤ h * h := Nat.mul_le_mul_right _ hh
      _ = h ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_mul] at hq
  have small : h ^ (k + 4) < q := by
    by_contra! bad
    exact hq.not_ge (Nat.pow_le_pow_left bad 2)
  have pq : 0 < q := by omega
  have half : 2 * h ≤ q ^ 2 := by nlinarith
  have ns : s ^ 3 * v ^ 2 ≠ q ^ 2 := by
    intro e
    have := uniq s 1 (s * v) q sf squarefree_one (by positivity) pq
      (by rw [← e]; ring)
    omega
  have nt : t ^ 3 * w ^ 2 ≠ q ^ 2 := by
    intro e
    have := uniq t 1 (t * w) q tf squarefree_one (by positivity) pq
      (by rw [← e]; ring)
    omega
  have diff : s ^ 3 * v ^ 2 ≠ t ^ 3 * w ^ 2 := by
    intro e
    apply hst
    apply uniq s t (s * v) (t * w) sf tf (by positivity) (by positivity)
    linear_combination e
  have upper := bound q h _ _ (s * v * (t * w)) hh pq (by positivity : 0 < s ^ 3 * v ^ 2)
    (by positivity : 0 < t ^ 3 * w ^ 2) ns nt diff cs ct ⟨s * t, by ring⟩
  have lower := Nat.mul_le_mul (large_factor hv half cs) (large_factor hw half ct)
  have impossible : q ^ 8 < q ^ 8 := by
    calc
      q ^ 8 = (q ^ 2 * q ^ 2) ^ 2 := by ring
      _ ≤ (2 * (s * v) ^ 3 * (2 * (t * w) ^ 3)) ^ 2 := Nat.pow_le_pow_left lower 2
      _ = 16 * (s * v * (t * w)) ^ 6 := by ring
      _ ≤ h ^ 4 * (h ^ k * q ^ 7) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hh 4) upper
      _ = h ^ (k + 4) * q ^ 7 := by ring
      _ < q * q ^ 7 := Nat.mul_lt_mul_of_pos_right small (by positivity)
      _ = q ^ 8 := by ring
  exact (lt_irrefl _) impossible

end Proof

end OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1_H2_R1
