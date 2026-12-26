import OMAStatements.S_mo_385301
import Mathlib

open OMA.S_mo_385301

theorem OMA.solution : type_of% @OMA.S_mo_385301.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Analytic calculus of Chen iterated integrals up to degree 2
    intro n γ γ' a b c hderiv hcont
    have hint1 : ∀ i u v, IntervalIntegrable (fun t => γ' t i) MeasureTheory.volume u v :=
      fun i u v => (hcont i).intervalIntegrable u v
    have hγcont : ∀ i, Continuous (fun t => γ t i) :=
      fun i => continuous_iff_continuousAt.mpr fun t => (hderiv t i).continuousAt
    have hint2 : ∀ i j u v w,
        IntervalIntegrable (fun t => (γ t i - γ u i) * γ' t j) MeasureTheory.volume v w :=
      fun i j u v w => (((hγcont i).sub continuous_const).mul (hcont j)).intervalIntegrable v w
    have hftc : ∀ i u v, iter1 γ' i u v = γ v i - γ u i := fun i u v =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t i) (hint1 i u v)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine ⟨hftc i a b, ?_, ?_⟩
      · rw [hftc i a c, hftc i a b, hftc i b c]; ring
      · rw [hftc i b a, hftc i a b]; ring
    · -- Shuffle identity via integration by parts (FTC on (γ_i(t) - γ_i(a)) * (γ_j(t) - γ_j(a)))
      intro i j
      have hd : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun s => (γ s i - γ a i) * (γ s j - γ a j))
            (γ' t i * (γ t j - γ a j) + (γ t i - γ a i) * γ' t j) t :=
        fun t _ => ((hderiv t i).sub_const _).mul ((hderiv t j).sub_const _)
      have hi_add : IntervalIntegrable
          (fun t => γ' t i * (γ t j - γ a j) + (γ t i - γ a i) * γ' t j)
          MeasureTheory.volume a b :=
        (((hcont i).mul ((hγcont j).sub continuous_const)).add
          (((hγcont i).sub continuous_const).mul (hcont j))).intervalIntegrable a b
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_add
      have hi_L : IntervalIntegrable (fun t => γ' t i * (γ t j - γ a j))
          MeasureTheory.volume a b :=
        ((hcont i).mul ((hγcont j).sub continuous_const)).intervalIntegrable a b
      have hi_R : IntervalIntegrable (fun t => (γ t i - γ a i) * γ' t j)
          MeasureTheory.volume a b := hint2 i j a a b
      rw [intervalIntegral.integral_add hi_L hi_R] at hres
      have hswap : (∫ t in a..b, γ' t i * (γ t j - γ a j)) = iter2 γ γ' j i a b := by
        unfold iter2
        exact intervalIntegral.integral_congr fun t _ => mul_comm _ _
      rw [hswap] at hres
      rw [hftc i a b, hftc j a b]
      unfold iter2 at hres ⊢
      linarith
    · -- Chen multiplicative identity at degree 2
      intro i j
      have hsplit : iter2 γ γ' i j a c =
          (∫ t in a..b, (γ t i - γ a i) * γ' t j) +
          (∫ t in b..c, (γ t i - γ a i) * γ' t j) :=
        (intervalIntegral.integral_add_adjacent_intervals (hint2 i j a a b) (hint2 i j a b c)).symm
      have hshift : (∫ t in b..c, (γ t i - γ a i) * γ' t j) =
          (γ b i - γ a i) * iter1 γ' j b c + iter2 γ γ' i j b c := by
        have hfn : (fun t => (γ t i - γ a i) * γ' t j) =
            (fun t => (γ b i - γ a i) * γ' t j + (γ t i - γ b i) * γ' t j) := by
          ext t; ring
        rw [hfn]
        have h1 : IntervalIntegrable (fun t => (γ b i - γ a i) * γ' t j)
            MeasureTheory.volume b c := (continuous_const.mul (hcont j)).intervalIntegrable b c
        have h2 : IntervalIntegrable (fun t => (γ t i - γ b i) * γ' t j)
            MeasureTheory.volume b c := hint2 i j b b c
        rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
        rfl
      rw [hsplit, hshift, hftc i a b]
      unfold iter2
      ring
  · -- (2) Group axioms for T_{≤2}(ℝ^n)
    intro n p q r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply Prod.ext <;> [ext i; ext i j] <;> simp [sigMul] <;> ring
    · apply Prod.ext <;> [ext i; ext i j] <;> simp [sigMul]
    · apply Prod.ext <;> [ext i; ext i j] <;> simp [sigMul]
    · apply Prod.ext <;> [ext i; ext i j] <;> simp [sigMul, sigInv] <;> ring
    · apply Prod.ext <;> [ext i; ext i j] <;> simp [sigMul, sigInv] <;> ring
  · -- (3) Shuffle locus is a subgroup
    intro n p q hp hq
    refine ⟨?_, ?_⟩
    · intro i j
      simp only [sigMul]
      linear_combination hp i j + hq i j
    · intro i j
      simp only [sigInv]
      linear_combination -hp i j
