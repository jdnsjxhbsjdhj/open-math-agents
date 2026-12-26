import OMAStatements.S_mo_509112

open OMA.S_mo_509112
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_509112.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ f g
    have zeroComp (r : R) : f * (-g * r) + g * (f * r) = 0 := by ring
    refine ⟨LinearMap.ext zeroComp, ?_⟩
    rintro ⟨a, b, h⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y e
      have e₁ : -g * x = -g * y := congrArg Prod.fst e
      have e₂ : f * x = f * y := congrArg Prod.snd e
      linear_combination a * e₂ - b * e₁ - (x - y) * h
    · ext p
      rcases p with ⟨x, y⟩
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      change f * x + g * y = 0 ↔ ∃ r, (-g * r, f * r) = (x, y)
      constructor
      · intro e
        refine ⟨a * y - b * x, Prod.ext ?_ ?_⟩
        · change -g * (a * y - b * x) = x
          linear_combination x * h - a * e
        · change f * (a * y - b * x) = y
          linear_combination y * h - b * e
      · rintro ⟨r, e⟩
        cases e
        exact zeroComp r
    · intro x
      refine ⟨(a * x, b * x), ?_⟩
      change f * (a * x) + g * (b * x) = x
      linear_combination x * h
  · intro bs a T hb window down up
    let step (i : Fin bs.length) : ℤ := bs[i.1]'i.2
    have pos (i : Fin bs.length) : 0 < step i := by
      change (0 : ℤ) < (bs[i.1]'i.2 : ℤ)
      exact_mod_cast hb _ (List.getElem_mem i.2)
    have total : ∑ i, step i = (bs.sum : ℤ) := by
      simp only [step, ← Nat.cast_sum]
      rw [← List.sum_ofFn, List.ofFn_getElem]
    have bounds (S : Finset (Fin bs.length)) (hne : S.Nonempty) :
        0 < ∑ i ∈ S, step i ∧ ∑ i ∈ S, step i ≤ (bs.sum : ℤ) := by
      refine ⟨Finset.sum_pos (fun i _ => pos i) hne, ?_⟩
      rw [← total]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (pos i).le)
    have upper (n : ℕ) : ∀ μ : ℤ, a ≤ μ → (μ - a).toNat = n → T μ := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro μ hμ hn
        by_cases hw : μ < a + (bs.sum : ℤ)
        · exact window μ hμ hw
        · apply down μ (by omega)
          intro S hS
          obtain ⟨hp, hle⟩ := bounds S hS
          change T (μ - ∑ i ∈ S, step i)
          apply ih (μ - (∑ i ∈ S, step i) - a).toNat
          · omega
          · omega
          · rfl
    have lower (n : ℕ) : ∀ μ : ℤ, μ < a → (a - μ).toNat = n → T μ := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro μ hμ hn
        apply up μ hμ
        intro S hS
        obtain ⟨hp, _⟩ := bounds S hS
        change T (μ + ∑ i ∈ S, step i)
        by_cases ha : a ≤ μ + ∑ i ∈ S, step i
        · exact upper _ _ ha rfl
        · apply ih (a - (μ + ∑ i ∈ S, step i)).toNat
          · omega
          · omega
          · rfl
    intro μ
    by_cases ha : a ≤ μ
    · exact upper _ μ ha rfl
    · exact lower _ μ (by omega) rfl
  · intro A _ k b K μ h
    let P := (Finset.univ : Finset (Fin k)).powerset
    let F (S : Finset (Fin k)) := (-1 : ℤ) ^ S.card • K (μ - ∑ i ∈ S, b i)
    have he : ∅ ∈ P := by simp [P]
    have hs := Finset.sum_erase_add P F he
    change ∑ S ∈ P, F S = 0 at h
    rw [h] at hs
    have hf : F ∅ = K μ := by simp [F]
    rw [hf] at hs
    change K μ = _
    calc
      K μ = -(∑ S ∈ P.erase ∅, F S) := by
        apply eq_neg_of_add_eq_zero_left
        simpa only [add_comm] using hs
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro S _
        simp [F, pow_succ, mul_neg, neg_zsmul]
  · have hp : (Finset.univ.filter (fun i : Fin 6 => 0 < pairLam (sym2Weights i))) = {1, 2} := by
      decide
    refine ⟨hp, ?_⟩
    rw [hp]
    decide
