import OMAStatements.S_mo_407764

namespace OMA.S_mo_407764

section Proof

variable {L0 L1 L2 : Type}
  [AddCommGroup L0] [Module ℂ L0]
  [AddCommGroup L1] [Module ℂ L1]
  [AddCommGroup L2] [Module ℂ L2]
  (L : DGLA L0 L1 L2) (φ : ℕ → L1) (ξ : L0)

private noncomputable def psi : ℕ → ℕ → L1
  | 0, _ => 0
  | n + 1, 0 => φ (n + 1)
  | n + 1, k + 1 => ((k + 1 : ℕ) : ℂ)⁻¹ •
      ((if n = 0 ∧ k = 0 then L.d0 ξ else 0) + (-2 : ℂ) • L.br01 ξ (psi n k))

private lemma psi_gt : ∀ n k, n < k → psi L φ ξ n k = 0
  | 0, _, _ => rfl
  | n + 1, k + 2, h => by simp [psi, psi_gt n (k + 1) (by omega)]
  | _ + 1, 0, h | _ + 1, 1, h => by omega

private lemma psi_succ_smul (n k : ℕ) :
    ((k + 1 : ℕ) : ℂ) • psi L φ ξ (n + 1) (k + 1) =
    (if n = 0 ∧ k = 0 then L.d0 ξ else 0) + (-2 : ℂ) • L.br01 ξ (psi L φ ξ n k) := by
  simp only [psi]
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero), one_smul]

private noncomputable def defect (n k : ℕ) : L2 :=
  L.d1 (psi L φ ξ n k) +
  ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
    L.br11 (psi L φ ξ i a) (psi L φ ξ (n - i) (k - a))

private lemma sum_range_symm {M : Type} [AddCommMonoid M] (n k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), f i (n - i) a (k - a) =
    ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), f (n - i) i (k - a) a := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp at hi ha
  congr 1 <;> omega

private lemma wsplit {M : Type} [AddCommGroup M] [Module ℂ M] (n k : ℕ) (g : ℕ → ℕ → M) :
    (k : ℂ) • ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), g i a =
    ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), (a : ℂ) • g i a +
    ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), ((k - a : ℕ) : ℂ) • g i a := by
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => ?_
  rw [← Nat.cast_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.1 ha)]

private lemma defect_step (n k : ℕ) :
    ((k + 1 : ℕ) : ℂ) • defect L φ ξ (n + 1) (k + 1) =
    (-2 : ℂ) • L.br02 ξ (defect L φ ξ n k) := by
  dsimp only [defect]
  rw [smul_add, ← map_smul, psi_succ_smul, map_add, map_smul, L.d1_br01]
  have hd0 : L.d1 (if n = 0 ∧ k = 0 then L.d0 ξ else 0) = 0 := by
    split_ifs <;> simp [L.d1_d0]
  have hsum_split :
      ((k + 1 : ℕ) : ℂ) •
        ∑ i ∈ Finset.range (n + 2), ∑ a ∈ Finset.range (k + 2),
          L.br11 (psi L φ ξ i a) (psi L φ ξ (n + 1 - i) (k + 1 - a)) =
      (2 : ℂ) • ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
        L.br11 (((a + 1 : ℕ) : ℂ) • psi L φ ξ (i + 1) (a + 1)) (psi L φ ξ (n - i) (k - a)) := by
    rw [wsplit, sum_range_symm (n + 1) (k + 1) fun i j a b =>
      (b : ℂ) • L.br11 (psi L φ ξ i a) (psi L φ ξ j b)]
    simp only [L.br11_symm (psi L φ ξ (n + 1 - _) _)]
    rw [← two_smul ℂ, Finset.sum_range_succ']
    congr 1
    simp only [psi.eq_1, map_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero, Nat.succ_sub_succ_eq_sub, map_smul,
      LinearMap.smul_apply]
  rw [hd0, zero_add, hsum_split]
  simp only [psi_succ_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, map_sum, L.jacobi011]
  rw [sum_range_symm n k fun i j a b => L.br11 (psi L φ ξ i a) (L.br01 ξ (psi L φ ξ j b))]
  simp only [L.br11_symm (psi L φ ξ (n - _) _)]
  have hδ : ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
      L.br11 (if i = 0 ∧ a = 0 then L.d0 ξ else 0) (psi L φ ξ (n - i) (k - a)) =
      L.br11 (L.d0 ξ) (psi L φ ξ n k) := by
    simp [Finset.sum_range_succ']
  rw [hδ]
  module

private lemma defect_eq_zero (hmc : IsMC L φ) : ∀ n k, defect L φ ξ n k = 0
  | n, 0 => by
    have : ∀ m, psi L φ ξ m 0 = φ m := fun m => by cases m <;> simp [psi, hmc.1]
    simpa [defect, this] using hmc.2 n
  | 0, k + 1 => by simp [defect, psi]
  | n + 1, k + 1 => by
    have h := defect_step L φ ξ n k
    rw [defect_eq_zero hmc n k, map_zero, smul_zero] at h
    exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))

end Proof

end OMA.S_mo_407764

theorem OMA.solution : type_of% @OMA.S_mo_407764.main := by
  intro L0 L1 L2 _ _ _ _ _ _ L φ hmc φ1' ⟨ξ, hφ1'⟩
  refine ⟨fun n => ∑ k ∈ Finset.range (n + 1), OMA.S_mo_407764.psi L φ ξ n k, ⟨?_, ?_⟩, ?_⟩
  · simp [OMA.S_mo_407764.psi]
  · intro n
    rw [← Finset.sum_eq_zero (s := Finset.range (n + 1)) fun k _ =>
      OMA.S_mo_407764.defect_eq_zero L φ ξ hmc n k]
    simp only [OMA.S_mo_407764.defect, Finset.sum_add_distrib, map_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [LinearMap.sum_apply]
    rw [Finset.sum_comm, Finset.sum_range_diag_flip (n + 1) fun a b =>
      L.br11 (OMA.S_mo_407764.psi L φ ξ i a) (OMA.S_mo_407764.psi L φ ξ (n - i) b),
      ← Finset.sum_subset (Finset.range_subset_range.2 (Finset.mem_range.1 hi))]
    · refine Finset.sum_congr rfl fun a ha => Finset.sum_subset
        (Finset.range_subset_range.2 (by simp at ha hi; omega)) fun b _ hb => ?_
      simp at hb
      simp [OMA.S_mo_407764.psi_gt L φ ξ (n - i) b (by omega)]
    · intro a _ ha
      simp at ha
      simp [OMA.S_mo_407764.psi_gt L φ ξ i a (by omega)]
  · simp [Finset.sum_range_succ, OMA.S_mo_407764.psi, hφ1']
