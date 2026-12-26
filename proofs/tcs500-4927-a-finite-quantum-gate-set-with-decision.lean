import OMAStatements.S_tcs500_4927_a_finite_quantum_gate_set_with_decision

open OMA.S_tcs500_4927_a_finite_quantum_gate_set_with_decision

namespace OMA_tcs500_4927_Proof

private lemma isUnitary_one {N : ℕ} : IsUnitary (1 : Matrix (Fin N) (Fin N) ℂ) := by
  unfold IsUnitary
  simp

private lemma isUnitary_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (A * B) := by
  unfold IsUnitary at *
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.conjTranspose A B,
    hA, Matrix.one_mul, hB]

private lemma evalCircuit_isUnitary {N : ℕ} (cs : List (Matrix (Fin N) (Fin N) ℂ))
    (hcs : ∀ U ∈ cs, IsUnitary U) : IsUnitary (evalCircuit cs) := by
  induction cs with
  | nil => exact isUnitary_one
  | cons U rest ih =>
    simp only [evalCircuit]
    exact isUnitary_mul (hcs U List.mem_cons_self)
      (ih (fun V hV => hcs V (List.mem_cons_of_mem U hV)))

private lemma unitary_measProb_sum {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : IsUnitary U) (x₀ : Fin N) :
    (∀ x, 0 ≤ measProb U x₀ x) ∧ (∑ x : Fin N, measProb U x₀ x) = 1 := by
  refine ⟨fun x => Complex.normSq_nonneg _, ?_⟩
  have hdiag : (U.conjTranspose * U) x₀ x₀ = 1 := by
    rw [hU]
    simp
  have hre := congrArg Complex.re hdiag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  apply Finset.sum_congr rfl
  intro x _
  unfold measProb
  simp [Complex.normSq_apply, Complex.mul_re]

private lemma decidable_mono {X : Type} {dim : X → ℕ}
    {G₁ G₂ : ∀ x, Set (Matrix (Fin (dim x)) (Fin (dim x)) ℂ)} {L : X → Prop}
    (hsub : ∀ x, G₁ x ⊆ G₂ x) (h : DecidableByGateSet dim G₁ L) :
    DecidableByGateSet dim G₂ L := by
  rcases h with ⟨circ, x₀, Acc, hG, hYes, hNo⟩
  exact ⟨circ, x₀, Acc, fun x U hU => hsub x (hG x U hU), hYes, hNo⟩

private lemma permMatrix_one {N : ℕ} :
    permMatrix (1 : Equiv.Perm (Fin N)) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp [permMatrix, Matrix.one_apply, eq_comm]

private lemma permMatrix_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permMatrix σ * permMatrix τ = permMatrix (σ * τ) := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  have hterm : ∀ k : Fin N,
      (if σ k = i then (1 : ℂ) else 0) * (if τ j = k then 1 else 0) =
      if k = τ j then (if σ (τ j) = i then 1 else 0) else 0 := by
    intro k
    by_cases hk : k = τ j
    · subst hk
      simp
    · have hk' : τ j ≠ k := Ne.symm hk
      simp [hk, hk']
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private lemma evalCircuit_isPermMatrix {N : ℕ} (cs : List (Matrix (Fin N) (Fin N) ℂ))
    (hcs : ∀ U ∈ cs, IsPermMatrix U) : IsPermMatrix (evalCircuit cs) := by
  induction cs with
  | nil => exact ⟨1, permMatrix_one.symm⟩
  | cons U rest ih =>
    rcases hcs U List.mem_cons_self with ⟨σ, rfl⟩
    rcases ih (fun V hV => hcs V (List.mem_cons_of_mem _ hV)) with ⟨τ, hτ⟩
    refine ⟨σ * τ, ?_⟩
    simp only [evalCircuit, hτ, permMatrix_mul]

private lemma permMatrix_measProb {N : ℕ} (σ : Equiv.Perm (Fin N)) (x₀ x : Fin N) :
    measProb (permMatrix σ) x₀ x = 0 ∨ measProb (permMatrix σ) x₀ x = 1 := by
  unfold measProb permMatrix
  simp only [Matrix.of_apply]
  split_ifs
  · right; simp
  · left; simp

private lemma invSqrt2_conj : starRingEnd ℂ invSqrt2 = invSqrt2 := by
  unfold invSqrt2
  simp

private lemma invSqrt2_mul_self : invSqrt2 * invSqrt2 = (2 : ℂ)⁻¹ := by
  unfold invSqrt2
  have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2c : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
    exact_mod_cast h2
  rw [← mul_inv, h2c]

private lemma invSqrt2_sq : invSqrt2 ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, invSqrt2_mul_self]

private lemma zeta8_mul_conj : starRingEnd ℂ zeta8 * zeta8 = 1 := by
  unfold zeta8
  rw [map_mul, invSqrt2_conj]
  have hstar : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by
    simp [sub_eq_add_neg]
  rw [hstar]
  calc
    invSqrt2 * (1 - Complex.I) * (invSqrt2 * (1 + Complex.I))
      = (invSqrt2 * invSqrt2) * ((1 - Complex.I) * (1 + Complex.I)) := by ring
    _ = (2 : ℂ)⁻¹ * (1 - Complex.I ^ 2) := by rw [invSqrt2_mul_self]; ring
    _ = 1 := by rw [Complex.I_sq]; norm_num

private lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  unfold zeta8
  calc
    (invSqrt2 * (1 + Complex.I)) ^ 2
      = (invSqrt2 * invSqrt2) * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
    _ = (2 : ℂ)⁻¹ * (1 + 2 * Complex.I + (-1)) := by rw [invSqrt2_mul_self, Complex.I_sq]
    _ = Complex.I := by ring

private lemma gateH_unitary : IsUnitary gateH := by
  unfold IsUnitary gateH
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, invSqrt2_conj,
      invSqrt2_mul_self] <;> norm_num

private lemma gateS_unitary : IsUnitary gateS := by
  unfold IsUnitary gateS
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma gateT_unitary : IsUnitary gateT := by
  unfold IsUnitary gateT
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, zeta8_mul_conj]

private lemma gateCNOT_unitary : IsUnitary gateCNOT := by
  unfold IsUnitary gateCNOT
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]

private lemma clifford_HY : gateH * pauliY * gateH.conjTranspose = -pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gateH, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, invSqrt2_conj]
  · calc
      invSqrt2 * Complex.I * invSqrt2 + invSqrt2 * Complex.I * invSqrt2
        = 2 * (invSqrt2 * invSqrt2) * Complex.I := by ring
      _ = 2 * (2 : ℂ)⁻¹ * Complex.I := by rw [invSqrt2_mul_self]
      _ = Complex.I := by norm_num
  · calc
      -(invSqrt2 * Complex.I * invSqrt2) + -(invSqrt2 * Complex.I * invSqrt2)
        = -2 * (invSqrt2 * invSqrt2) * Complex.I := by ring
      _ = -2 * (2 : ℂ)⁻¹ * Complex.I := by rw [invSqrt2_mul_self]
      _ = -Complex.I := by norm_num

private lemma clifford_1q_rels :
    gateH * pauliX * gateH.conjTranspose = pauliZ ∧
    gateH * pauliZ * gateH.conjTranspose = pauliX ∧
    gateH * pauliY * gateH.conjTranspose = -pauliY ∧
    gateS * pauliX * gateS.conjTranspose = pauliY ∧
    gateS * pauliY * gateS.conjTranspose = -pauliX ∧
    gateS * pauliZ * gateS.conjTranspose = pauliZ := by
  refine ⟨?_, ?_, clifford_HY, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateH, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, invSqrt2_conj, invSqrt2_mul_self] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateH, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, invSqrt2_conj, invSqrt2_mul_self] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateS, pauliX, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateS, pauliX, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateS, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]

private lemma kron2_eq_of (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A B = !![A 0 0 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 0, A 0 1 * B 0 1;
                   A 0 0 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 0, A 0 1 * B 1 1;
                   A 1 0 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 0, A 1 1 * B 0 1;
                   A 1 0 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 0, A 1 1 * B 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma clifford_cnot_rels :
    gateCNOT * kron2 pauliX pauliI * gateCNOT.conjTranspose = kron2 pauliX pauliX ∧
    gateCNOT * kron2 pauliI pauliX * gateCNOT.conjTranspose = kron2 pauliI pauliX ∧
    gateCNOT * kron2 pauliZ pauliI * gateCNOT.conjTranspose = kron2 pauliZ pauliI ∧
    gateCNOT * kron2 pauliI pauliZ * gateCNOT.conjTranspose = kron2 pauliZ pauliZ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp_rw [kron2_eq_of]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [gateCNOT, pauliI, pauliX, pauliZ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_four])

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma cliffordH_symp {n : ℕ} (j : Fin n) (u v : PauliVec n) :
    sympInner (cliffordH j u) (cliffordH j v) = sympInner u v := by
  unfold sympInner cliffordH
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    ring
  · simp [Function.update_of_ne hij]

private lemma cliffordH_invol {n : ℕ} (j : Fin n) (u : PauliVec n) :
    cliffordH j (cliffordH j u) = u := by
  unfold cliffordH
  ext i <;> by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij]
  · subst hij; simp
  · simp [Function.update_of_ne hij]

private lemma cliffordS_symp {n : ℕ} (j : Fin n) (u v : PauliVec n) :
    sympInner (cliffordS j u) (cliffordS j v) = sympInner u v := by
  unfold sympInner cliffordS
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    have h1 : u.1 i * (v.2 i + v.1 i) + (u.2 i + u.1 i) * v.1 i =
        (u.1 i * v.2 i + u.2 i * v.1 i) + (u.1 i * v.1 i + u.1 i * v.1 i) := by ring
    rw [h1, zmod2_add_self, add_zero]
  · simp [Function.update_of_ne hij]

private lemma cliffordS_invol {n : ℕ} (j : Fin n) (u : PauliVec n) :
    cliffordS j (cliffordS j u) = u := by
  unfold cliffordS
  ext i
  · rfl
  · by_cases hij : i = j
    · subst hij
      simp only [Function.update_self]
      rw [add_assoc, zmod2_add_self, add_zero]
    · simp [Function.update_of_ne hij]

private lemma cliffordCNOT_symp {n : ℕ} {c t : Fin n} (hct : c ≠ t) (u v : PauliVec n) :
    sympInner (cliffordCNOT c t u) (cliffordCNOT c t v) = sympInner u v := by
  unfold sympInner cliffordCNOT
  have htc : t ≠ c := hct.symm
  have hsub : ∀ f : Fin n → ZMod 2,
      ∑ i : Fin n, f i = f c + f t + ∑ i ∈ Finset.univ.erase c |>.erase t, f i := by
    intro f
    have ht_mem : t ∈ (Finset.univ : Finset (Fin n)).erase c :=
      Finset.mem_erase.mpr ⟨htc, Finset.mem_univ t⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ ht_mem, add_assoc]
  rw [hsub, hsub]
  have hrest :
      ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase c).erase t,
        (Function.update u.1 t (u.1 t + u.1 c) i * Function.update v.2 c (v.2 c + v.2 t) i +
          Function.update u.2 c (u.2 c + u.2 t) i * Function.update v.1 t (v.1 t + v.1 c) i) =
      ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase c).erase t,
        (u.1 i * v.2 i + u.2 i * v.1 i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hit : i ≠ t := (Finset.mem_erase.mp hi).1
    have hic : i ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [Function.update_of_ne hit, Function.update_of_ne hic]
  rw [hrest]
  congr 1
  simp only [Function.update_self, Function.update_of_ne hct, Function.update_of_ne htc]
  have hcancel :
      (u.1 c * (v.2 c + v.2 t) + (u.2 c + u.2 t) * v.1 c) +
      ((u.1 t + u.1 c) * v.2 t + u.2 t * (v.1 t + v.1 c)) =
      (u.1 c * v.2 c + u.2 c * v.1 c + (u.1 t * v.2 t + u.2 t * v.1 t)) +
      ((u.1 c * v.2 t + u.2 t * v.1 c) + (u.1 c * v.2 t + u.2 t * v.1 c)) := by ring
  rw [hcancel, zmod2_add_self, add_zero]

private lemma cliffordCNOT_invol {n : ℕ} {c t : Fin n} (hct : c ≠ t) (u : PauliVec n) :
    cliffordCNOT c t (cliffordCNOT c t u) = u := by
  unfold cliffordCNOT
  have htc : t ≠ c := hct.symm
  ext i
  · by_cases hit : i = t
    · subst hit
      simp only [Function.update_self, Function.update_of_ne hct]
      rw [add_assoc, zmod2_add_self, add_zero]
    · simp [Function.update_of_ne hit]
  · by_cases hic : i = c
    · subst hic
      simp only [Function.update_self, Function.update_of_ne htc]
      rw [add_assoc, zmod2_add_self, add_zero]
    · simp [Function.update_of_ne hic]

private lemma gateT_sq : gateT * gateT = gateS := by
  unfold gateT gateS
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, zeta8_sq]

private lemma gateS_pow_four : gateS ^ 4 = 1 := by
  have h2 : gateS * gateS = !![1, 0; 0, (-1 : ℂ)] := by
    unfold gateS
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : gateS ^ 4 = (gateS * gateS) * (gateS * gateS) := by
    simp [pow_succ, mul_assoc]
  rw [h4, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gateT_pow_eight : gateT ^ 8 = 1 := by
  have h : gateT ^ 8 = (gateT * gateT) ^ 4 := by
    simp [pow_succ, mul_assoc]
  rw [h, gateT_sq, gateS_pow_four]

private lemma gateT_not_clifford : ¬ IsSignedPauli (gateT * pauliX * gateT.conjTranspose) := by
  rintro ⟨c, hc, P, hP, hEq⟩
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hEq
  have hLHS : (gateT * pauliX * gateT.conjTranspose) 1 0 = zeta8 := by
    simp [gateT, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  rw [hLHS] at h10
  have hinv : invSqrt2 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    unfold invSqrt2
    simp
  have hre : zeta8.re = Real.sqrt 2 / 2 := by
    unfold zeta8
    rw [hinv]
    simp
  have him : zeta8.im = Real.sqrt 2 / 2 := by
    unfold zeta8
    rw [hinv]
    simp
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hprod : zeta8.re * zeta8.im ≠ 0 := by
    rw [hre, him]
    exact ne_of_gt (mul_pos hpos hpos)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hP
  rcases hc with rfl | rfl | rfl | rfl <;>
    rcases hP with rfl | rfl | rfl | rfl <;>
    (simp [pauliI, pauliX, pauliY, pauliZ] at h10; exact hprod (by rw [h10]; simp))

end OMA_tcs500_4927_Proof

theorem OMA.solution :
    type_of% @OMA.S_tcs500_4927_a_finite_quantum_gate_set_with_decision.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N cs hcs
    have hU := OMA_tcs500_4927_Proof.evalCircuit_isUnitary cs hcs
    exact ⟨hU, OMA_tcs500_4927_Proof.unitary_measProb_sum hU⟩
  · intro X dim G₁ G₂ L hsub hdec
    exact OMA_tcs500_4927_Proof.decidable_mono hsub hdec
  · intro N cs hcs
    have hP := OMA_tcs500_4927_Proof.evalCircuit_isPermMatrix cs hcs
    refine ⟨hP, ?_⟩
    rcases hP with ⟨σ, hσ⟩
    intro x₀ x
    rw [hσ]
    exact OMA_tcs500_4927_Proof.permMatrix_measProb σ x₀ x
  · refine ⟨OMA_tcs500_4927_Proof.gateH_unitary, OMA_tcs500_4927_Proof.gateS_unitary,
      OMA_tcs500_4927_Proof.gateT_unitary, OMA_tcs500_4927_Proof.gateCNOT_unitary, ?_⟩
    have h1 := OMA_tcs500_4927_Proof.clifford_1q_rels
    have h2 := OMA_tcs500_4927_Proof.clifford_cnot_rels
    exact ⟨h1.1, h1.2.1, OMA_tcs500_4927_Proof.clifford_HY, h1.2.2.2.1, h1.2.2.2.2.1,
      h1.2.2.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  · intro n j c t u v
    exact ⟨OMA_tcs500_4927_Proof.cliffordH_symp j u v,
      OMA_tcs500_4927_Proof.cliffordH_invol j u,
      OMA_tcs500_4927_Proof.cliffordS_symp j u v,
      OMA_tcs500_4927_Proof.cliffordS_invol j u,
      fun hct => ⟨OMA_tcs500_4927_Proof.cliffordCNOT_symp hct u v,
        OMA_tcs500_4927_Proof.cliffordCNOT_invol hct u⟩⟩
  · exact ⟨OMA_tcs500_4927_Proof.gateT_sq, OMA_tcs500_4927_Proof.gateT_pow_eight,
      OMA_tcs500_4927_Proof.gateT_not_clifford⟩
