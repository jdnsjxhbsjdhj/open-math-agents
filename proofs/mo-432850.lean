import OMAStatements.S_mo_432850
import Mathlib

open OMA.S_mo_432850

namespace W432850

section
variable {F : Type} [Field F] {m : ℕ} {χ χW : ℤ} (D : FillingCohomology F m χ χW)

instance (k : ℕ) : AddCommGroup (D.A k) := D.groupA k
instance (k : ℕ) : AddCommGroup (D.B k) := D.groupB k
instance (k : ℕ) : AddCommGroup (D.C k) := D.groupC k
instance (k : ℕ) : Module F (D.A k) := D.moduleA k
instance (k : ℕ) : Module F (D.B k) := D.moduleB k
instance (k : ℕ) : Module F (D.C k) := D.moduleC k
instance (k : ℕ) : FiniteDimensional F (D.A k) := D.finA k
instance (k : ℕ) : FiniteDimensional F (D.B k) := D.finB k
instance (k : ℕ) : FiniteDimensional F (D.C k) := D.finC k

lemma dimC (k : ℕ) (hk : k < m + 1) : Module.finrank F (D.C k) = Module.finrank F (D.B k) :=
  (LinearEquiv.ofBijective (D.res k) (D.res_bijective k hk)).finrank_eq

lemma dimB_low (k : ℕ) (hk : k < m) : Module.finrank F (D.B k) = Module.finrank F (D.A k) :=
  (LinearEquiv.ofBijective (D.π k) ⟨LinearMap.ker_eq_bot.1 (D.gysin_A_low k (by omega)),
    LinearMap.range_eq_top.1 (D.gysin_B_low k hk)⟩).finrank_eq.symm

open Classical in
lemma dimB_top : Module.finrank F (D.B m) =
    Module.finrank F (D.A m) + if (χ : F) = 0 then 1 else 0 := by
  have h0 : m = 0 + m := (zero_add m).symm
  have h1 : m + 1 = 0 + (m + 1) := (zero_add _).symm
  have h2 := LinearMap.finrank_range_add_finrank_ker (D.fib h0)
  rw [D.gysin_B h0, D.gysin_fib h0 h1, LinearMap.finrank_range_of_inj
    (LinearMap.ker_eq_bot.1 (D.gysin_A_low m (by omega)))] at h2
  have h3 : Module.finrank F (LinearMap.ker (D.e h1)) = if (χ : F) = 0 then 1 else 0 := by
    split_ifs with h
    · rw [(D.euler_class h1).2 h, LinearMap.ker_zero, finrank_top, D.dimA_zero]
    · have hne : LinearMap.ker (D.e h1) ≠ ⊤ := fun h' =>
        h ((D.euler_class h1).1 (LinearMap.ker_eq_top.1 h'))
      have := Submodule.finrank_lt hne
      rw [D.dimA_zero] at this
      omega
  omega

include D in
open Classical in
lemma eulers : χW = χ + (-1) ^ m * (1 + if (χ : F) = 0 then 1 else 0) := by
  have h1 := D.eulerW
  have h2 := D.euler
  rw [Finset.sum_range_succ, D.dimA_top, Finset.sum_range_succ] at h2
  rw [Finset.sum_range_succ, dimC D m (by omega), dimB_top D] at h1
  have h3 : ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (Module.finrank F (D.C k) : ℤ) =
      ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (Module.finrank F (D.A k) : ℤ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [dimC D k (by omega), dimB_low D k hk]
  have h4 : χW = ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (Module.finrank F (D.A k) : ℤ) +
      (-1) ^ m * ((Module.finrank F (D.A m) + if (χ : F) = 0 then 1 else 0 : ℕ) : ℤ) := by
    rw [← h3]; exact h1
  have h5 : χ = ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (Module.finrank F (D.A k) : ℤ) +
      (-1) ^ m * (Module.finrank F (D.A m) : ℤ) + (-1) ^ (m + 1) * ((1 : ℕ) : ℤ) := h2
  rw [Nat.cast_add] at h4
  have h6 : (((if (χ : F) = 0 then 1 else 0 : ℕ)) : ℤ) = if (χ : F) = 0 then 1 else 0 := by
    split_ifs <;> simp
  rw [h6] at h4
  rw [pow_succ] at h5
  push_cast at h5
  linear_combination h4 - h5

lemma vanish (h : (χ : F) = 0) (k : ℕ) (h0 : 0 < k) (hk : k < m + 1) : Subsingleton (D.A k) := by
  refine ⟨fun x y => sub_eq_zero.1 ?_⟩
  generalize x - y = a
  by_contra ha
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk.le
  obtain ⟨b, hb⟩ := D.duality hj.symm a ha
  apply hb
  have h1 : m + 1 = 0 + (m + 1) := (zero_add _).symm
  have h2 : D.π (m + 1) (D.cupA hj.symm a b) = 0 := by
    obtain ⟨a', ha'⟩ := (D.res_bijective k hk).2 (D.π k a)
    obtain ⟨b', hb'⟩ := (D.res_bijective j (by omega)).2 (D.π j b)
    rw [D.π_cup, ← ha', ← hb', ← D.res_cup]
    haveI := D.subcritical (m + 1) (by omega)
    have : D.cupC hj.symm a' b' = 0 := Subsingleton.elim _ _
    rw [this, map_zero]
  have h3 : D.cupA hj.symm a b ∈ LinearMap.ker (D.π (m + 1)) := h2
  rw [D.gysin_A h1, (D.euler_class h1).2 h, LinearMap.range_zero] at h3
  exact h3

end

/-- The middle Betti number of a closed oriented surface is even. -/
lemma surface {χ χW : ℤ} (D : FillingCohomology ℚ 1 χ χW) : Even (Module.finrank ℚ (D.A 1)) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  let b := Module.finBasis ℚ (D.A 1)
  let φ : D.A (1 + 1) ≃ₗ[ℚ] ℚ := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_self]; exact D.dimA_top)
  have h11 : 1 + 1 = 1 + 1 := rfl
  let J : Matrix (Fin (Module.finrank ℚ (D.A 1))) (Fin (Module.finrank ℚ (D.A 1))) ℚ :=
    fun i j => φ (D.cupA h11 (b i) (b j))
  have hJ : J.transpose = -J := by
    ext i j
    show φ (D.cupA h11 (b j) (b i)) = -φ (D.cupA h11 (b i) (b j))
    have := D.cupA_comm h11 (b j) (b i)
    rw [this, map_smul]
    norm_num
  have hdet : J.det = 0 := by
    have h1 : J.det = -J.det := by
      conv_lhs => rw [← Matrix.det_transpose, hJ, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow]
      ring
    linarith
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have ha : (∑ i, v i • b i) ≠ 0 := by
    intro h
    apply hv
    funext i
    exact Fintype.linearIndependent_iff.1 b.linearIndependent v h i
  obtain ⟨c, hc⟩ := D.duality h11 _ ha
  apply hc
  have : D.cupA h11 (∑ i, v i • b i) = 0 := by
    refine b.ext fun j => ?_
    apply φ.injective
    have h2 := congrFun hv0 j
    rw [LinearMap.zero_apply, map_zero, map_sum, LinearMap.sum_apply, map_sum]
    simpa [Matrix.vecMul, dotProduct, J] using h2
  rw [this, LinearMap.zero_apply]

lemma part1 (m : ℕ) (χ χW : ℤ) (hm : 1 ≤ m)
    (H : ∀ (F : Type) [Field F], FillingCohomology F m χ χW) :
      (χ = 1 ∨ χ = -1) ∨
      (χ = 0 ∧ Odd (m + 1) ∧ ∀ (F : Type) [Field F], ∀ k, 0 < k → k < m + 1 →
        Subsingleton ((H F).A k)) := by
  classical
  by_cases h0 : χ = 0
  · right
    have hv : ∀ (F : Type) [Field F], ∀ k, 0 < k → k < m + 1 → Subsingleton ((H F).A k) :=
      fun F _ k h1 h2 => vanish (H F) (by rw [h0]; simp) k h1 h2
    refine ⟨h0, ?_, hv⟩
    have h1 := (H ℚ).euler
    rw [Finset.sum_range_succ, Finset.sum_range_succ', (H ℚ).dimA_top] at h1
    have h2 : ∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 1) * (Module.finrank ℚ ((H ℚ).A (k + 1)) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      haveI := hv ℚ (k + 1) (by omega) (by have := Finset.mem_range.1 hk; omega)
      rw [Module.finrank_zero_of_subsingleton]; simp
    have h3 : χ = 0 + (-1) ^ 0 * ((1 : ℕ) : ℤ) + (-1) ^ (m + 1) * ((1 : ℕ) : ℤ) := by
      rw [← h2]
      have h5 := (H ℚ).dimA_zero
      rw [h5] at h1
      exact h1
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    rw [hodd.neg_one_pow, h0] at h3
    norm_num at h3
  · left
    by_contra hne
    push_neg at hne
    have hab : χ.natAbs ≠ 1 := by omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hab
    haveI := Fact.mk hp
    have e1 := eulers (H ℚ)
    have e2 := eulers (H (ZMod p))
    have h1 : ((χ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h0
    have h2 : ((χ : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hdvd
    rw [if_neg h1] at e1
    rw [if_pos h2] at e2
    have h3 : ((-1 : ℤ)) ^ m = 0 := by linarith
    exact pow_ne_zero m (by norm_num) h3

end W432850

open W432850 in
theorem OMA.solution : type_of% @OMA.S_mo_432850.main := by
  refine ⟨part1, fun χ χW => ⟨fun H => ?_⟩⟩
  have h1 := part1 1 χ χW le_rfl H
  have h2 := surface (H ℚ)
  have h3 := (H ℚ).euler
  have h4 : χ = (Module.finrank ℚ ((H ℚ).A 0) : ℤ) - Module.finrank ℚ ((H ℚ).A 1) +
      Module.finrank ℚ ((H ℚ).A (1 + 1)) := by
    refine h3.trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have h5 : Module.finrank ℚ ((H ℚ).A 0) = 1 := (H ℚ).dimA_zero
  have h6 : Module.finrank ℚ ((H ℚ).A (1 + 1)) = 1 := (H ℚ).dimA_top
  rw [h5, h6] at h4
  obtain ⟨r, hr⟩ := h2
  rcases h1 with h1 | ⟨_, ⟨s, hs⟩, _⟩
  · rw [hr] at h4
    push_cast at h4
    omega
  · omega
