import OMAStatements.S_mo_495507

open OMA.S_mo_495507

namespace OMA.P495507

lemma exp_cobd {ι : Type} (a : ι → ι → ℂ) (i j k : ι) :
    Complex.exp (cobd a i j k) =
      Complex.exp (a j k) * (Complex.exp (a i k))⁻¹ * Complex.exp (a i j) := by
  unfold cobd
  rw [Complex.exp_add, Complex.exp_sub, div_eq_mul_inv]

lemma partA (ι : Type) (F : ι → ι → ι → Prop) (c : ι → ι → ι → ℂ) :
    (∃ b : ι → ι → ℂˣ, ∀ i j k, F i j k → Complex.exp (c i j k) = (mcobd b i j k : ℂ)) ↔
      (∃ (a : ι → ι → ℂ) (n : ι → ι → ι → ℤ), ∀ i j k, F i j k →
        c i j k = cobd a i j k + 2 * Real.pi * Complex.I * n i j k) := by
  constructor
  · rintro ⟨b, hb⟩
    let a : ι → ι → ℂ := fun i j => Complex.log (b i j : ℂ)
    have ha : ∀ i j, Complex.exp (a i j) = (b i j : ℂ) := fun i j =>
      Complex.exp_log (b i j).ne_zero
    have key : ∀ i j k, F i j k → Complex.exp (c i j k - cobd a i j k) = 1 := by
      intro i j k h
      rw [Complex.exp_sub, hb i j k h, exp_cobd, ha, ha, ha]
      simp only [mcobd, Units.val_mul, Units.val_inv_eq_inv_val]
      apply div_self
      exact mul_ne_zero (mul_ne_zero (b j k).ne_zero (inv_ne_zero (b i k).ne_zero)) (b i j).ne_zero
    have hn : ∀ i j k, ∃ n : ℤ, F i j k → c i j k - cobd a i j k = n * (2 * Real.pi * Complex.I) := by
      intro i j k
      by_cases h : F i j k
      · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (key i j k h)
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose n hn using hn
    refine ⟨a, n, fun i j k h => ?_⟩
    have := hn i j k h
    linear_combination this
  · rintro ⟨a, n, h⟩
    refine ⟨fun i j => Units.mk0 (Complex.exp (a i j)) (Complex.exp_ne_zero _), fun i j k hF => ?_⟩
    rw [h i j k hF, Complex.exp_add, exp_cobd]
    have : Complex.exp (2 * Real.pi * Complex.I * n i j k) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨n i j k, by ring⟩
    rw [this, mul_one]
    simp [mcobd]

lemma partC (c : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∃ a : Fin 4 → Fin 4 → ℂ, ∀ i j k : Fin 4, i < j → j < k → c i j k = cobd a i j k) ↔
      phi c = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    unfold phi
    rw [ha 0 1 2 (by decide) (by decide), ha 0 1 3 (by decide) (by decide),
      ha 0 2 3 (by decide) (by decide), ha 1 2 3 (by decide) (by decide)]
    unfold cobd; ring
  · intro hφ
    unfold phi at hφ
    refine ⟨fun i j => if i = 1 ∧ j = 2 then c 0 1 2 else if i = 1 ∧ j = 3 then c 0 1 3
      else if i = 2 ∧ j = 3 then c 0 2 3 else 0, ?_⟩
    intro i j k h1 h2
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cobd] at h1 h2 ⊢
    all_goals first | rfl | linear_combination hφ | linear_combination -hφ | skip
    done

end OMA.P495507

open OMA.P495507

theorem OMA.solution : type_of% @OMA.S_mo_495507.main := by
  refine ⟨partA, fun ι a i j k => exp_cobd a i j k, partC, ?_⟩
  intro c
  have hA := partA (Fin 4) (fun i j k => i < j ∧ j < k) c
  have e1 : (∃ b : Fin 4 → Fin 4 → ℂˣ, ∀ i j k : Fin 4, i < j → j < k →
      Complex.exp (c i j k) = (mcobd b i j k : ℂ)) ↔
      ∃ b : Fin 4 → Fin 4 → ℂˣ, ∀ i j k : Fin 4, (i < j ∧ j < k) →
        Complex.exp (c i j k) = (mcobd b i j k : ℂ) := by
    simp only [and_imp]
  rw [e1, hA]
  constructor
  · rintro ⟨a, n, h⟩
    refine ⟨n 0 1 2 - n 0 1 3 + n 0 2 3 - n 1 2 3, ?_⟩
    unfold phi
    rw [h 0 1 2 ⟨by decide, by decide⟩, h 0 1 3 ⟨by decide, by decide⟩,
      h 0 2 3 ⟨by decide, by decide⟩, h 1 2 3 ⟨by decide, by decide⟩]
    unfold cobd; push_cast; ring
  · rintro ⟨n, hn⟩
    let c' : Fin 4 → Fin 4 → Fin 4 → ℂ := fun i j k =>
      c i j k - (if i = 1 ∧ j = 2 ∧ k = 3 then 2 * Real.pi * Complex.I * (-n) else 0)
    have hc' : phi c' = 0 := by
      unfold phi at hn ⊢
      simp [c']
      linear_combination hn
    obtain ⟨a, ha⟩ := (partC c').2 hc'
    refine ⟨a, fun i j k => if i = 1 ∧ j = 2 ∧ k = 3 then -n else 0, fun i j k h => ?_⟩
    have := ha i j k h.1 h.2
    simp only [c'] at this
    show c i j k = cobd a i j k + 2 * Real.pi * Complex.I *
      ((if i = 1 ∧ j = 2 ∧ k = 3 then -n else 0 : ℤ) : ℂ)
    split_ifs at this ⊢ with hh
    all_goals (try push_cast); linear_combination this
