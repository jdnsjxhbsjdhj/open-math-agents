import OMAStatements.S_mo_405974

open OMA.S_mo_405974
open Complex

namespace OMA.P405974

theorem q_smul (n : ℕ) (a : ℂ) (z : Fin n → ℂ) : q n (a • z) = a ^ 2 * q n z := by
  simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem fibers (n : ℕ) (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ z, q n (e z) = t ↔ q n z = s := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_eq_mul_self (t / s)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
    rcases ha with h | h
    · exact ht h
    · exact hs h
  refine ⟨LinearEquiv.smulOfNeZero ℂ _ a ha0, fun z => ?_⟩
  show q n (a • z) = t ↔ q n z = s
  rw [q_smul, sq, ← ha]
  constructor
  · intro h
    calc q n z = (s / t) * (t / s * q n z) := by field_simp
      _ = s := by rw [h]; field_simp
  · intro h; rw [h]; field_simp

theorem hasDeriv (n : ℕ) (z : Fin n → ℂ) :
    HasFDerivAt (q n) (∑ i, (2 • z i ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) z := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (x := z)
    (fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) i z).pow 2)
  exact h

theorem crit (n : ℕ) (z : Fin n → ℂ) : fderiv ℂ (q n) z = 0 ↔ z = 0 := by
  rw [(hasDeriv n z).fderiv]
  constructor
  · intro h
    funext j
    have := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ => L (Pi.single j 1)) h
    simp [ContinuousLinearMap.sum_apply, Pi.single_apply] at this
    simpa using this
  · rintro rfl
    ext x
    simp

theorem c_sq (θ : ℝ) : c θ ^ 2 = Complex.exp (θ * I) := by
  rw [c, sq, ← Complex.exp_add]
  congr 1
  ring

theorem mono :
    Continuous c ∧ c 0 = 1 ∧ c (2 * Real.pi) = -1 ∧
      (∀ (n : ℕ) (θ : ℝ) (z : Fin n → ℂ), q n (c θ • z) = Complex.exp (θ * I) * q n z) ∧
      (∀ (n : ℕ) (s : ℂ), 1 ≤ n → s ≠ 0 → (∃ z, q n z = s) ∧ ∀ z, q n z = s → -z ≠ z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold c; fun_prop
  · simp [c]
  · rw [c]
    have : ((2 * Real.pi : ℝ) : ℂ) * I / 2 = Real.pi * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  · intro n θ z
    rw [q_smul, c_sq]
  · intro n s hn hs
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_eq_mul_self s
      refine ⟨Pi.single ⟨0, hn⟩ a, ?_⟩
      simp [q, Pi.single_apply, ha, sq]
    · intro z hz h
      apply hs
      have : z = 0 := by
        funext i
        have := congrFun h i
        simp only [Pi.neg_apply] at this
        show z i = 0
        linear_combination (-(1 : ℂ) / 2) * this
      rw [← hz, this]
      simp [q]

end OMA.P405974

open OMA.P405974 in
theorem OMA.solution : type_of% @OMA.S_mo_405974.main :=
  ⟨fibers, crit, mono⟩
