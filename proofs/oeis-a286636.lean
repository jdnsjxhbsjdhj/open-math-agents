import OMAStatements.S_oeis_a286636

/-! The four-square blocks, sign elimination, and square-factor cancellation
follow the repository proof of the Bruck–Ryser theorem for projective planes. -/

namespace OMA.S_oeis_a286636

open Matrix
open scoped Classical

/-- Left multiplication by a fixed quaternion on each block of four coordinates. -/
private def fourMap (k : ℕ) (a b c d : ℚ) :
    (Fin k × Fin 4 → ℚ) →ₗ[ℚ] (Fin k × Fin 4 → ℚ) where
  toFun x p :=
    let v := fun j ↦ x (p.1, j)
    ![a * v 0 - b * v 1 - c * v 2 - d * v 3,
      a * v 1 + b * v 0 + c * v 3 - d * v 2,
      a * v 2 - b * v 3 + c * v 0 + d * v 1,
      a * v 3 + b * v 2 - c * v 1 + d * v 0] p.2
  map_add' x y := by
    ext ⟨i, j⟩
    fin_cases j <;> simp <;> ring
  map_smul' t x := by
    ext ⟨i, j⟩
    fin_cases j <;> simp <;> ring

private theorem fourMap_norm (k : ℕ) (a b c d : ℚ) (x : Fin k × Fin 4 → ℚ) :
    (∑ i, (fourMap k a b c d x i) ^ 2) =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ∑ i, (x i) ^ 2 := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simpa [Fin.sum_univ_succ, fourMap, mul_add, add_assoc] using
    euler_four_squares a b c d (x (i, 0)) (x (i, 1)) (x (i, 2)) (x (i, 3))

/-- Choose a sign at each pivot, preserving the extra coordinate throughout. -/
private theorem eliminate {ι : Type} [Fintype ι]
    (f : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ)) :
    ∃ z : Option ι → ℚ, z none = 1 ∧ ∀ i, (f z i) ^ 2 = (z (some i)) ^ 2 := by
  suffices h : ∀ s : Finset ι, ∀ g : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ),
      ∃ z, z none = 1 ∧ ∀ i ∈ s, (g z i) ^ 2 = (z (some i)) ^ 2 by
    simpa using h Finset.univ f
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun _ ↦ 1, rfl, by simp⟩
  | @insert i s hi ih =>
    intro g
    let u : Option ι → ℚ := Pi.single (some i) 1
    let l : (Option ι → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i).comp g
    obtain ⟨e, he, hd⟩ : ∃ e : ℚ, e ^ 2 = 1 ∧ e - l u ≠ 0 := by
      by_cases h : l u = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr (Ne.symm h)⟩
    -- Correct only coordinate i so that the two linear forms agree up to sign.
    let k := (e - l u)⁻¹ • (l - e • LinearMap.proj (some i))
    let C := LinearMap.id (R := ℚ) (M := Option ι → ℚ) + k.smulRight u
    have hfix (x) (j) (hj : j ≠ some i) : C x j = x j := by
      simp [C, u, Pi.single_eq_of_ne hj]
    have hpivot (x) : l (C x) = e * C x (some i) := by
      change l (x + k x • u) = e * (x (some i) + k x * u (some i))
      rw [map_add, map_smul, show u (some i) = 1 from Pi.single_eq_same ..]
      simp only [smul_eq_mul, mul_one, k, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.proj_apply]
      field_simp
      ring
    obtain ⟨x, hx, hs⟩ := ih (g.comp C)
    refine ⟨C x, (hfix x none (by simp)).trans hx, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · change (l (C x)) ^ 2 = _
      rw [hpivot, mul_pow, he, one_mul]
    · rw [hfix x _ (by simpa using ne_of_mem_of_not_mem hj hi)]
      exact hs j hj

/-- Removing a nonzero square factor preserves parity at every prime congruent to 3 mod 4. -/
private theorem cancelSquare {n w d u : ℕ} (hn : n ≠ 0) (hw : w ≠ 0)
    (h : n * w ^ 2 = d ^ 2 + u ^ 2) : ∃ a b, n = a ^ 2 + b ^ 2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h₄
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hm := Nat.primeFactors_mono (dvd_mul_right n (w ^ 2)) (mul_ne_zero hn (pow_ne_zero 2 hw)) hp
  have hv := Nat.eq_sq_add_sq_iff.mp ⟨d, u, h⟩ p hm h₄
  rw [padicValNat.mul hn (pow_ne_zero 2 hw), padicValNat.pow] at hv
  exact (Nat.even_add.mp hv).mpr (even_two_mul _)

private theorem descend {n : ℕ} (hn : n ≠ 0) (s t : ℚ)
    (h : (n : ℚ) = s ^ 2 + t ^ 2) : ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  apply cancelSquare hn (w := s.den * t.den) (d := s.num.natAbs * t.den)
    (u := t.num.natAbs * s.den) (mul_ne_zero s.den_ne_zero t.den_ne_zero)
  rw [← s.num_div_den, ← t.num_div_den] at h
  field_simp at h
  zify
  simp only [mul_pow, sq_abs]
  qify
  linear_combination h

/-- Replace the paired coordinates by quaternion blocks and keep one free coordinate. -/
private def embed {m : ℕ} (B : (Fin m × Fin 4 → ℚ) →ₗ[ℚ] (Fin m × Fin 4 → ℚ)) :
    (Option (Fin m × Fin 4) → ℚ) →ₗ[ℚ] (Fin m × Fin 4 ⊕ Fin 2 → ℚ) where
  toFun x := Sum.elim (B (fun i ↦ x (some i))) (fun j ↦ if j = 0 then x none else 0)
  map_add' x y := by
    ext (i | j)
    · exact congrFun (B.map_add (fun i ↦ x (some i)) (fun i ↦ y (some i))) i
    · by_cases hj : j = 0 <;> simp [hj]
  map_smul' t x := by
    ext (i | j)
    · exact congrFun (B.map_smul t (fun i ↦ x (some i))) i
    · by_cases hj : j = 0 <;> simp [hj]

/-- Cancel the coordinates in the four-square blocks against the corresponding
output coordinates of a rational similarity. -/
private theorem similarity_two_squares {m n : ℕ} (hn : n ≠ 0)
    (F : (Fin m × Fin 4 ⊕ Fin 2 → ℚ) →ₗ[ℚ] (Fin m × Fin 4 ⊕ Fin 2 → ℚ))
    (hF : ∀ x, ∑ i, (F x i) ^ 2 = (n : ℚ) * ∑ i, (x i) ^ 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  have hq : (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℚ) := by exact_mod_cast habcd
  let B := fourMap m a b c d
  let E := embed B
  let H : (Fin m × Fin 4 ⊕ Fin 2 → ℚ) →ₗ[ℚ] (Fin m × Fin 4 → ℚ) :=
    { toFun := fun x i ↦ x (Sum.inl i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  obtain ⟨x, hx, hcancel⟩ := eliminate ((n : ℚ)⁻¹ • H.comp (F.comp E))
  have hcancel' (i : Fin m × Fin 4) :
      (F (E x) (Sum.inl i)) ^ 2 = (n : ℚ) ^ 2 * (x (some i)) ^ 2 := by
    have hi := hcancel i
    change ((n : ℚ)⁻¹ * F (E x) (Sum.inl i)) ^ 2 = _ at hi
    field_simp at hi
    linear_combination hi
  have hnrm := hF (E x)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hnrm
  simp only [hcancel', ← Finset.mul_sum] at hnrm
  have hblock : (∑ i, (E x (Sum.inl i)) ^ 2) = (n : ℚ) * ∑ i, (x (some i)) ^ 2 := by
    change (∑ i : Fin m × Fin 4, (B (fun i ↦ x (some i)) i) ^ 2) = _
    simpa only [hq] using fourMap_norm m a b c d (fun i ↦ x (some i))
  rw [hblock, Fin.sum_univ_two, Fin.sum_univ_two] at hnrm
  have hzero : E x (Sum.inr 1) = 0 := rfl
  have hone : E x (Sum.inr 0) = 1 := by simpa [E, embed] using hx
  rw [hzero, hone] at hnrm
  apply descend hn (F (E x) (Sum.inr 0)) (F (E x) (Sum.inr 1))
  linear_combination -hnrm

private theorem conference_two_squares {k : ℕ} (hk : k % 4 = 2)
    (hc : HasConference k) : ∃ a b : ℕ, k - 1 = a ^ 2 + b ^ 2 := by
  obtain ⟨A, -, hA⟩ := hc
  let m := k / 4
  let ι := Fin m × Fin 4 ⊕ Fin 2
  have hk₂ : 2 ≤ k := by omega
  have hn : k - 1 ≠ 0 := by omega
  let e : Fin k ≃ ι := Fintype.equivOfCardEq (by
    change Fintype.card (Fin k) = Fintype.card (Fin m × Fin 4 ⊕ Fin 2)
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod]
    dsimp [m]
    omega)
  let Aq := A.map (Int.castRingHom ℚ)
  have hq : Aq * Aqᵀ = ((k - 1 : ℕ) : ℚ) • 1 := by
    have hcq := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ ↦ M.map (Int.castRingHom ℚ)) hA
    rw [Matrix.map_mul] at hcq
    change Aq * Aqᵀ = _ at hcq
    rw [hcq]
    ext i j
    change ((((k : ℤ) - 1) * (1 : Matrix (Fin k) (Fin k) ℤ) i j : ℤ) : ℚ) =
      ((k - 1 : ℕ) : ℚ) * (1 : Matrix (Fin k) (Fin k) ℚ) i j
    by_cases h : i = j
    · subst j
      simp [Nat.cast_sub (show 1 ≤ k by omega)]
    · simp [h]
  let R := Matrix.reindexRingEquiv ℚ e
  let C := R Aq
  have hC : C * Cᵀ = ((k - 1 : ℕ) : ℚ) • 1 := by
    have ht : R (Aqᵀ) = Cᵀ := rfl
    change R Aq * Cᵀ = _
    rw [← ht, ← map_mul, hq]
    calc
      R (((k - 1 : ℕ) : ℚ) • 1) = ((k - 1 : ℕ) : ℚ) • R 1 := rfl
      _ = _ := by rw [map_one]
  apply similarity_two_squares hn Cᵀ.mulVecLin
  intro x
  change (∑ i, (Cᵀ *ᵥ x) i ^ 2) = _
  simp only [pow_two]
  change (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) = ((k - 1 : ℕ) : ℚ) * (x ⬝ᵥ x)
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hC,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

end OMA.S_oeis_a286636

open OMA.S_oeis_a286636

theorem OMA.solution : type_of% @OMA.S_oeis_a286636.main := by
  intro conjecture
  ext k
  change (k % 4 = 2 ∧ HasConference k) ↔ (Even k ∧ ∃ x y : ℕ, k = x ^ 2 + y ^ 2 + 1)
  constructor
  · rintro ⟨hk, hc⟩
    obtain ⟨a, b, hab⟩ := conference_two_squares hk hc
    exact ⟨⟨k / 2, by omega⟩, a, b, by omega⟩
  · rintro ⟨⟨j, hj⟩, a, b, hab⟩
    have square_mod (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      rw [pow_two, Nat.mul_mod]
      have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hx with h | h | h | h <;> simp [h]
    have hk : k % 4 = 2 := by
      rcases square_mod a with ha | ha <;> rcases square_mod b with hb | hb <;> omega
    exact ⟨hk, conjecture k hk ⟨a, b, by omega⟩⟩
