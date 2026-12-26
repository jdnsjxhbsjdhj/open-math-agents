import OMAStatements.S_mo_277959
import Mathlib

namespace OMA.P_mo_277959

open OMA.S_mo_277959

private lemma quat_neg_star (a b c d : ℝ) :
    -star (⟨a, b, c, d⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) = ⟨-a, b, c, d⟩ := by
  exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)

private lemma quat_add_mk (a1 b1 c1 d1 a2 b2 c2 d2 : ℝ) :
    (⟨a1, b1, c1, d1⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) + ⟨a2, b2, c2, d2⟩ =
      ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2⟩ :=
  QuaternionAlgebra.mk_add_mk a1 b1 c1 d1 a2 b2 c2 d2

private lemma quat_smul_mk (c a b d e : ℝ) :
    c • (⟨a, b, d, e⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) = ⟨c * a, c * b, c * d, c * e⟩ :=
  QuaternionAlgebra.smul_mk c a b d e

private lemma quat_neg_mk (a b c d : ℝ) :
    -(⟨a, b, c, d⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) = ⟨-a, -b, -c, -d⟩ :=
  neg_eq_iff_add_eq_zero.mpr (by rw [quat_add_mk]; exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp))

private lemma quat_star_mk (a b c d : ℝ) :
    star (⟨a, b, c, d⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) = ⟨a, -b, -c, -d⟩ := by
  calc star (⟨a, b, c, d⟩ : QuaternionAlgebra ℝ (-1) 0 (-1))
      = -(-star (⟨a, b, c, d⟩ : QuaternionAlgebra ℝ (-1) 0 (-1))) := (neg_neg _).symm
    _ = -(⟨-a, b, c, d⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) := by rw [quat_neg_star]
    _ = ⟨a, -b, -c, -d⟩ := by rw [quat_neg_mk, neg_neg]

private lemma star_mul_comm_spPQ {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) (Quaternion ℝ)}
    (hA : A ∈ spPQ m) (hB : B ∈ spPQ m) : A * B - B * A ∈ spPQ m := by
  intro i j
  have hterm : ∀ X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) (Quaternion ℝ), X ∈ spPQ m → Y ∈ spPQ m →
      (signM m i * signM m j) • star ((X * Y) j i) = (Y * X) i j := fun X Y hX hY => by
    simp only [Matrix.mul_apply, star_sum, star_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← neg_mul_neg (Y i k), ← hY i k, ← hX k j, smul_mul_smul_comm]
    congr 1
    unfold signM
    split_ifs <;> norm_num
  simp only [Matrix.sub_apply, star_sub, smul_sub, hterm A B hA hB, hterm B A hB hA]
  abel

private lemma finrank_spQ (n : ℕ) : Module.finrank ℝ (spQ n) = n * (2 * n + 1) := by
  let P := {p : Fin n × Fin n // p.1 < p.2}
  let I := (Fin n × Fin 3) ⊕ (P × Fin 4)
  have hIcard : Fintype.card I = n * (2 * n + 1) := by
    simp only [I, P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
      Fintype.card_product_filter_lt]
    qify
    rw [Nat.cast_choose_two]
    ring
  let qMk (a b c d : ℝ) : Quaternion ℝ := ⟨a, b, c, d⟩
  let entryFn (v : I → ℝ) (i j : Fin n) : Quaternion ℝ :=
    if h : i < j then
      qMk (v (Sum.inr (⟨(i, j), h⟩, 0))) (v (Sum.inr (⟨(i, j), h⟩, 1)))
          (v (Sum.inr (⟨(i, j), h⟩, 2))) (v (Sum.inr (⟨(i, j), h⟩, 3)))
    else if h' : j < i then
      qMk (-v (Sum.inr (⟨(j, i), h'⟩, 0))) (v (Sum.inr (⟨(j, i), h'⟩, 1)))
          (v (Sum.inr (⟨(j, i), h'⟩, 2))) (v (Sum.inr (⟨(j, i), h'⟩, 3)))
    else
      qMk 0 (v (Sum.inl (i, 0))) (v (Sum.inl (i, 1))) (v (Sum.inl (i, 2)))
  let toMat : (I → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    { toFun := fun v => Matrix.of (entryFn v)
      map_add' := fun u w => by
        apply Matrix.ext; intro i j
        simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, entryFn]
        split_ifs with h1 h2
        · rfl
        · dsimp only [qMk]
          exact ((quat_add_mk _ _ _ _ _ _ _ _).trans (by rw [← neg_add])).symm
        · dsimp only [qMk]
          exact ((quat_add_mk _ _ _ _ _ _ _ _).trans (by rw [add_zero])).symm
      map_smul' := fun c u => by
        apply Matrix.ext; intro i j
        simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, entryFn]
        split_ifs with h1 h2
        · rfl
        · dsimp only [qMk]
          exact ((quat_smul_mk _ _ _ _ _).trans (by rw [mul_neg])).symm
        · dsimp only [qMk]
          exact ((quat_smul_mk _ _ _ _ _).trans (by rw [mul_zero])).symm }
  have hmem : ∀ v, toMat v ∈ spQ n := by
    intro v i j
    simp only [toMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, entryFn]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 : ¬(j < i) := not_lt_of_gt hlt
      simp only [h1, hlt, ↓reduceDIte]
      exact (quat_star_mk _ _ _ _).trans (quat_neg_mk _ _ _ _).symm
    · simp only [lt_irrefl, ↓reduceDIte]
      exact (quat_star_mk _ _ _ _).trans ((quat_neg_mk _ _ _ _).trans (by rw [neg_zero])).symm
    · have h1 : ¬(i < j) := not_lt_of_gt hgt
      simp only [h1, hgt, ↓reduceDIte]
      exact (quat_star_mk _ _ _ _).trans ((quat_neg_mk _ _ _ _).trans (by rw [neg_neg])).symm
  have hinj : Function.Injective (toMat.codRestrict (spQ n) hmem) := by
    intro u w h
    have hm := congrArg Subtype.val h
    funext x
    rcases x with ⟨i, c⟩ | ⟨⟨⟨a, b⟩, hab⟩, c⟩
    · have hij := congrFun (congrFun hm i) i
      simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.of_apply, entryFn, lt_irrefl, ↓reduceDIte] at hij
      fin_cases c
      · exact congrArg QuaternionAlgebra.imI hij
      · exact congrArg QuaternionAlgebra.imJ hij
      · exact congrArg QuaternionAlgebra.imK hij
    · have hij := congrFun (congrFun hm a) b
      simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.of_apply, entryFn, dif_pos hab] at hij
      fin_cases c
      · exact congrArg QuaternionAlgebra.re hij
      · exact congrArg QuaternionAlgebra.imI hij
      · exact congrArg QuaternionAlgebra.imJ hij
      · exact congrArg QuaternionAlgebra.imK hij
  have hsurj : Function.Surjective (toMat.codRestrict (spQ n) hmem) := by
    rintro ⟨A, hA⟩
    let v : I → ℝ := fun x => match x with
      | Sum.inl (i, 0) => (A i i).imI
      | Sum.inl (i, 1) => (A i i).imJ
      | Sum.inl (i, 2) => (A i i).imK
      | Sum.inr (⟨(a, b), _⟩, 0) => (A a b).re
      | Sum.inr (⟨(a, b), _⟩, 1) => (A a b).imI
      | Sum.inr (⟨(a, b), _⟩, 2) => (A a b).imJ
      | Sum.inr (⟨(a, b), _⟩, 3) => (A a b).imK
    refine ⟨v, Subtype.ext ?_⟩
    apply Matrix.ext; intro i j
    simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, entryFn]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [dif_pos hlt]; exact QuaternionAlgebra.ext rfl rfl rfl rfl
    · simp only [lt_irrefl, ↓reduceDIte]
      have hre : (A i i).re = 0 := by
        have := congrArg QuaternionAlgebra.re (hA i i); simp at this; linarith
      exact QuaternionAlgebra.ext (by dsimp only [qMk]; exact hre.symm) rfl rfl rfl
    · rw [dif_neg (not_lt_of_gt hgt), dif_pos hgt]
      have h := hA i j
      have hij : A i j = -star (A j i) := by
        calc A i j = -(-A i j) := (neg_neg _).symm
          _ = -star (A j i) := by rw [← h]
      rw [hij]
      have hst : -star (A j i) = (⟨-(A j i).re, (A j i).imI, (A j i).imJ, (A j i).imK⟩ :
          QuaternionAlgebra ℝ (-1) 0 (-1)) := quat_neg_star _ _ _ _
      rw [hst]
  rw [← (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi, hIcard]

private lemma finrank_kPart (m : ℕ) : Module.finrank ℝ (kPart m) = m * (2 * m + 1) + 3 := by
  let e : kPart m ≃ₗ[ℝ] (spQ m × spQ 1) :=
    { toFun := fun x =>
        (⟨x.1.submatrix Fin.castSucc Fin.castSucc, fun i j => by
            have h := x.2.1 i.castSucc j.castSucc
            have hs : signM m i.castSucc * signM m j.castSucc = 1 := by
              simp [signM, i.isLt, j.isLt]
            simpa [hs] using h⟩,
         ⟨Matrix.of fun _ _ => x.1 (Fin.last m) (Fin.last m), fun _ _ => by
            have h := x.2.1 (Fin.last m) (Fin.last m)
            have hs : signM m (Fin.last m) * signM m (Fin.last m) = 1 := by
              simp [signM]
            simpa [hs] using h⟩)
      invFun := fun ⟨⟨B, hB⟩, ⟨C, hC⟩⟩ =>
        ⟨Matrix.of fun i j =>
            if hi : i.1 < m then
              if hj : j.1 < m then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
            else
              if hj : j.1 < m then 0 else C 0 0,
         ⟨fun i j => by
            simp only [Matrix.of_apply]
            by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
            · have hs : signM m i * signM m j = 1 := by simp [signM, hi, hj]
              simp only [hs, one_smul, dif_pos hi, dif_pos hj]
              exact hB ⟨i.1, hi⟩ ⟨j.1, hj⟩
            · simp [hi, hj]
            · simp [hi, hj]
            · have hs : signM m i * signM m j = 1 := by simp [signM, hi, hj]
              simp only [hs, one_smul, dif_neg hi, dif_neg hj]
              exact hC 0 0,
          fun i j hne => by
            simp only [Matrix.of_apply, signM] at hne ⊢
            split_ifs at hne ⊢ <;> simp_all⟩⟩
      map_add' := fun x y => by
        exact Prod.ext (Subtype.ext (Matrix.ext fun _ _ => rfl)) (Subtype.ext (Matrix.ext fun _ _ => rfl))
      map_smul' := fun c x => by
        exact Prod.ext (Subtype.ext (Matrix.ext fun _ _ => rfl)) (Subtype.ext (Matrix.ext fun _ _ => rfl))
      left_inv := fun ⟨A, _, hblk⟩ => by
        apply Subtype.ext; apply Matrix.ext; intro i j
        simp only [Matrix.of_apply]
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [dif_pos hi, dif_pos hj, Matrix.submatrix_apply]; rfl
        · simp only [dif_pos hi, dif_neg hj]
          exact (hblk i j (by simp [signM, hi, hj]; norm_num)).symm
        · simp only [dif_neg hi, dif_pos hj]
          exact (hblk i j (by simp [signM, hi, hj]; norm_num)).symm
        · simp only [dif_neg hi, dif_neg hj]
          have hi' : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
          have hj' : j = Fin.last m := Fin.ext (by have := j.isLt; simp [Fin.val_last]; omega)
          subst hi'; subst hj'; rfl
      right_inv := fun ⟨⟨B, _⟩, ⟨C, _⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext; apply Matrix.ext; intro i j
          simp [Matrix.of_apply, Matrix.submatrix_apply, i.isLt, j.isLt]
        · apply Subtype.ext; apply Matrix.ext; intro i j
          have h0i : i = 0 := Subsingleton.elim i 0
          have h0j : j = 0 := Subsingleton.elim j 0
          subst h0i; subst h0j
          simp [Matrix.of_apply, Fin.val_last] }
  rw [e.finrank_eq, Module.finrank_prod, finrank_spQ m, finrank_spQ 1]

private lemma finrank_pPart (m : ℕ) : Module.finrank ℝ (pPart m) = 4 * m := by
  let e : pPart m ≃ₗ[ℝ] (Fin m → Quaternion ℝ) :=
    { toFun := fun x i => x.1 i.castSucc (Fin.last m)
      invFun := fun v =>
        ⟨Matrix.of fun i j =>
            if hi : i.1 < m then
              if j.1 < m then 0 else v ⟨i.1, hi⟩
            else
              if hj : j.1 < m then star (v ⟨j.1, hj⟩) else 0,
         ⟨fun i j => by
            simp only [Matrix.of_apply]
            by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
            · simp [hi, hj]
            · have hs : signM m i * signM m j = -1 := by simp [signM, hi, hj]
              simp [hs, hi, hj]
            · have hs : signM m i * signM m j = -1 := by simp [signM, hi, hj]
              simp [hs, hi, hj]
            · simp [hi, hj],
          fun i j heq => by
            simp only [Matrix.of_apply, signM] at heq ⊢
            split_ifs at heq ⊢ <;> (try norm_num at heq) <;> simp_all⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨A, hA, hoff⟩ => by
        apply Subtype.ext; apply Matrix.ext; intro i j
        simp only [Matrix.of_apply]
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [dif_pos hi, if_pos hj]
          exact (hoff i j (by simp [signM, hi, hj])).symm
        · simp only [dif_pos hi, if_neg hj]
          have hj' : j = Fin.last m := Fin.ext (by have := j.isLt; simp [Fin.val_last]; omega)
          subst hj'; rfl
        · simp only [dif_neg hi, dif_pos hj]
          have hi' : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
          subst hi'
          have h := hA (Fin.last m) j
          have hs : signM m (Fin.last m) * signM m j = -1 := by simp [signM, hj]
          rw [hs, neg_one_smul] at h
          have : A (Fin.last m) j = star (A j (Fin.last m)) := by
            exact neg_injective h.symm
          rw [this]; rfl
        · simp only [dif_neg hi, dif_neg hj]
          exact (hoff i j (by simp [signM, hi, hj])).symm
      right_inv := fun v => by
        funext i
        simp [Matrix.of_apply, i.isLt, Fin.val_last] }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four, mul_comm]

end OMA.P_mo_277959

open OMA.P_mo_277959 OMA.S_mo_277959 in
theorem OMA.solution : type_of% @OMA.S_mo_277959.main := by
  refine ⟨?_, finrank_spQ, fun m A B hA hB => star_mul_comm_spPQ hA hB, ?_, ?_, ?_⟩
  · intro n A B hA hB i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, star_sub, star_sum, star_mul]
    have h1 : ∑ k : Fin n, star (B k i) * star (A j k) = ∑ k : Fin n, B i k * A k j :=
      Finset.sum_congr rfl fun k _ => by rw [hB i k, hA k j, neg_mul_neg]
    have h2 : ∑ k : Fin n, star (A k i) * star (B j k) = ∑ k : Fin n, A i k * B k j :=
      Finset.sum_congr rfl fun k _ => by rw [hA i k, hB k j, neg_mul_neg]
    rw [h1, h2]; abel
  · intro m A B
    have hmul_mem : ∀ {X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) (Quaternion ℝ)},
        ((∀ i j, signM m i ≠ signM m j → X i j = 0) → (∀ i j, signM m i ≠ signM m j → Y i j = 0) →
          ∀ i j, signM m i ≠ signM m j → (X * Y - Y * X) i j = 0) ∧
        ((∀ i j, signM m i ≠ signM m j → X i j = 0) → (∀ i j, signM m i = signM m j → Y i j = 0) →
          ∀ i j, signM m i = signM m j → (X * Y - Y * X) i j = 0) ∧
        ((∀ i j, signM m i = signM m j → X i j = 0) → (∀ i j, signM m i = signM m j → Y i j = 0) →
          ∀ i j, signM m i ≠ signM m j → (X * Y - Y * X) i j = 0) := by
      intro X Y
      have hs : ∀ i k j : Fin (m + 1), signM m i ≠ signM m j →
          signM m i ≠ signM m k ∨ signM m k ≠ signM m j := fun i k j h => by
        by_contra hc; push Not at hc; exact h (hc.1.trans hc.2)
      refine ⟨fun hX hY i j hne => ?_, fun hX hY i j heq => ?_, fun hX hY i j hne => ?_⟩
      · simp only [Matrix.sub_apply, Matrix.mul_apply]
        have s1 : ∑ k, X i k * Y k j = 0 := Finset.sum_eq_zero fun k _ => by
          rcases hs i k j hne with h | h <;> simp [hX, hY, h]
        have s2 : ∑ k, Y i k * X k j = 0 := Finset.sum_eq_zero fun k _ => by
          rcases hs i k j hne with h | h <;> simp [hX, hY, h]
        rw [s1, s2, sub_self]
      · simp only [Matrix.sub_apply, Matrix.mul_apply]
        have s1 : ∑ k, X i k * Y k j = 0 := Finset.sum_eq_zero fun k _ => by
          by_cases hk : signM m i = signM m k
          · simp [hY k j (hk.symm.trans heq)]
          · simp [hX i k hk]
        have s2 : ∑ k, Y i k * X k j = 0 := Finset.sum_eq_zero fun k _ => by
          by_cases hk : signM m i = signM m k
          · simp [hY i k hk]
          · simp [hX k j (fun e => hk (heq.trans e.symm))]
        rw [s1, s2, sub_self]
      · simp only [Matrix.sub_apply, Matrix.mul_apply]
        have hsign2 : ∀ i k j : Fin (m + 1), signM m i ≠ signM m j →
            signM m i = signM m k ∨ signM m k = signM m j := fun i k j h => by
          simp only [signM] at h ⊢; split_ifs at h ⊢ <;> simp_all
        have s1 : ∑ k, X i k * Y k j = 0 := Finset.sum_eq_zero fun k _ => by
          rcases hsign2 i k j hne with h | h <;> simp [hX, hY, h]
        have s2 : ∑ k, Y i k * X k j = 0 := Finset.sum_eq_zero fun k _ => by
          rcases hsign2 i k j hne with h | h <;> simp [hX, hY, h]
        rw [s1, s2, sub_self]
    exact ⟨fun hA hB => ⟨star_mul_comm_spPQ hA.1 hB.1, (hmul_mem).1 hA.2 hB.2⟩,
      fun hA hB => ⟨star_mul_comm_spPQ hA.1 hB.1, (hmul_mem).2.1 hA.2 hB.2⟩,
      fun hA hB => ⟨star_mul_comm_spPQ hA.1 hB.1, (hmul_mem).2.2 hA.2 hB.2⟩⟩
  · intro m
    refine ⟨finrank_kPart m, finrank_pPart m, ?_⟩
    rw [finrank_spQ (m + 1), finrank_spQ m, finrank_spQ 1]
    have h1 : (m + 1) * (2 * (m + 1) + 1) = m * (2 * m + 1) + 3 + 4 * m := by ring
    omega
  · intro m
    constructor
    · have h1 : 4 * (m + 1) ^ 2 = (m + 1) * (2 * m + 3) + m * (2 * m + 3) + 1 := by ring
      omega
    · intro hm
      have h1 : 4 * (m + 1) ^ 2 = (m + 1) * (2 * m + 3) + m * (2 * m + 3) + 1 := by ring
      have hpos : 0 < m * (2 * m + 3) := by nlinarith
      omega
