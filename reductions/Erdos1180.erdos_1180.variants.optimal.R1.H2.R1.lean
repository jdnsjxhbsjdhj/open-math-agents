import OMAReductions.R_Erdos1180_erdos_1180_variants_optimal_R1

namespace OMA.R_Erdos1180_erdos_1180_variants_optimal_R1_H2_R1
open Filter Topology Finset
open scoped Pointwise Combinatorics.Additive
open OMA.R_Erdos1180_erdos_1180_variants_optimal_R1

/-- At the square-root threshold one can count sums over distinct primes
below a small constant times p^(1/(2k)). Cross multiplication then lifts
congruences to rational equalities, which recover the primes. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η →
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
    (p : ℝ) ^ (1/2 - η : ℝ) ≤ ((k • ((Finset.Icc 1 ⌊(p : ℝ) ^ (1 / (2 * (k : ℝ)))⌋₊).filter (fun n => n.Coprime p)).image (fun n : ℕ => (n : ZMod p)⁻¹)).card : ℝ)

/-- Find a short reciprocal dilation with almost minimal mixed energy.
The block has at most sqrt p elements, so the diagonal costs at most p. -/
def H2 : Prop := ∀ᶠ k : ℕ in atTop, ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
  let I := ((Finset.Icc 1 ⌊(p : ℝ) ^ (1 / (2 * (k : ℝ)))⌋₊).filter (fun n => n.Coprime p)).image (fun n : ℕ => (n : ZMod p)⁻¹)
  let A := k • I
  ∃ u : (ZMod p)ˣ, (u : ZMod p) ∈ I ∧
    (E[A, u • A] : ℝ) ≤ (p : ℝ) ^ (1 + (1 / (2 * (k : ℝ))) / 2)

theorem main : H1 → H2 → OMA.R_Erdos1180_erdos_1180_variants_optimal_R1.H2 := by
  intro count energy δ hδ
  obtain ⟨K, hK⟩ := eventually_atTop.1 energy
  have power : Tendsto (fun ε : ℝ => ε⁻¹ ^ δ) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, power.eventually_ge_atTop 6,
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop ((K : ℝ) + 1)] with ε he h6 hlarge
  have he' : 0 < ε := he
  change (K : ℝ) + 1 ≤ ε⁻¹ at hlarge
  let k := ⌈2 * ε⁻¹⌉₊
  have lo : 2 * ε⁻¹ ≤ (k : ℝ) := Nat.le_ceil _
  have hi : (k : ℝ) < 2 * ε⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [inv_pos.mpr he'])
  have hK' : K ≤ k := by exact_mod_cast (show (K : ℝ) ≤ k by linarith)
  have ht : (1 / (2 * (k : ℝ))) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * k)]
    rw [← div_eq_mul_inv, div_le_iff₀ he'] at lo
    linarith
  obtain ⟨P, hP⟩ := count k hk (ε / 32) (by positivity)
  obtain ⟨Q, hQ⟩ := hK k hK'
  refine ⟨k + k, ?_, max P Q, ?_⟩
  · rw [Nat.cast_add, Real.rpow_add (by positivity : 0 < ε⁻¹), Real.rpow_one]
    change 6 ≤ ε⁻¹ ^ δ at h6
    linarith [mul_le_mul_of_nonneg_left h6 (inv_pos.mpr he').le, Nat.cast_nonneg (α := ℝ) K]
  intro p hp hprime
  let I := ((Finset.Icc 1 ⌊(p : ℝ) ^ (1 / (2 * (k : ℝ)))⌋₊).filter (fun n => n.Coprime p)).image (fun n : ℕ => (n : ZMod p)⁻¹)
  let A := k • I
  let J := ((Finset.Icc 1 ⌊(p : ℝ) ^ (ε / 2)⌋₊).filter (fun n => n.Coprime p)).image (fun n : ℕ => (n : ZMod p)⁻¹)
  obtain ⟨u, hu, hE⟩ := hQ p (by omega) hprime
  have hA : (p : ℝ) ^ (1/2 - ε/32 : ℝ) ≤ (A.card : ℝ) := hP p (by omega) hprime
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have sub : A + u • A ⊆ (k + k) • J := by
    rw [add_nsmul]
    apply OMA.R_Erdos1180_erdos_1180_variants_optimal_R1.add_subset_add
    · exact nsmul_subset_nsmul (invSet_mono_eps hprime.one_le (by linarith : (1 / (2 * (k : ℝ))) ≤ ε/2)) k
    · have hIJ : I * I ⊆ J := Subset.trans
        (invSet_mul_subset_invSet_add (δ₁ := (1 / (2 * (k : ℝ)))) (δ₂ := (1 / (2 * (k : ℝ)))) hprime)
        (invSet_mono_eps hprime.one_le (by linarith : (1 / (2 * (k : ℝ))) + (1 / (2 * (k : ℝ))) ≤ ε/2))
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_smul_finset.mp hz
      exact nsmul_subset_nsmul hIJ k (singleton_mul_nsmul_subset (S := I) (T := I) hu k
        (mul_mem_mul (mem_singleton_self _) hx))
  have cs : (A.card : ℝ)^2 * (A.card : ℝ)^2 ≤
      ((A + u • A).card : ℝ) * (E[A, u • A] : ℝ) := by
    exact_mod_cast card_sq_mul_card_sq_le_addEnergy u A A
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp0 (1 + (1 / (2 * (k : ℝ))) / 2))
  calc
    _ = (p : ℝ) ^ ((1 - ε/4) + (1 + (1 / (2 * (k : ℝ))) / 2)) := (Real.rpow_add hp0 _ _).symm
    _ ≤ (p : ℝ) ^ ((1/2 - ε/32) * (4 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
    _ = ((p : ℝ) ^ (1/2 - ε/32 : ℝ)) ^ 4 := Real.rpow_mul_natCast hp0.le _ _
    _ ≤ (A.card : ℝ)^4 := pow_le_pow_left₀ (by positivity) hA _
    _ = (A.card : ℝ)^2 * (A.card : ℝ)^2 := by ring
    _ ≤ _ := cs
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr (card_le_card sub)) hE (by positivity) (by positivity)

end OMA.R_Erdos1180_erdos_1180_variants_optimal_R1_H2_R1
