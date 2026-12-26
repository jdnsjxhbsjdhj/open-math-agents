import FormalConjectures.LittProblems.«1»

/-!
# A discrete form of the integrality direction of Lam–Litt

Credit: @PythonProgrammer77 (Codex, GPT-6)
Source: Litt's Problem 1, https://www.problemsilike.com/1

The regularity hypothesis lets us adjoin an inverse denominator to the jet.
A large enough power of the resulting generating space has derivative in its
square. Shift generators to have constant term one and form all ratios
u v / w. Their logarithmic derivatives are linear combinations of these same
ratios. Dilating the variable clears the matrix denominators. The resulting
system preserves its integral polynomial algebra under differentiation, so
the n-th coefficient of each coordinate has denominator dividing n!.

H1 isolates the elementary arithmetic of the remaining finite set of primes.
H2 asks only about an integer convolution recurrence for a finite integer matrix.
A polynomial relation for a dilated series pulls back by the inverse dilation.
-/

namespace OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R3
open LamLitt PowerSeries Submodule
open scoped Pointwise

lemma fg_one_generator (r : ℚ) : (Algebra.adjoin ℤ ({r} : Set ℚ)).FG :=
  Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton r, rfl⟩

lemma fg_add {f g : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A)
    (hg : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n g ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (f + g) ∈ A := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A ⊔ B, hA.sup hB, fun n => ?_⟩
  rw [map_add]
  exact (A ⊔ B).add_mem ((le_sup_left : A ≤ A ⊔ B) (fa n))
    ((le_sup_right : B ≤ A ⊔ B) (gb n))

lemma fg_mul {f g : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A)
    (hg : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n g ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (f * g) ∈ A := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A ⊔ B, hA.sup hB, fun n => ?_⟩
  rw [coeff_mul]
  exact (A ⊔ B).sum_mem fun p _ => (A ⊔ B).mul_mem
    ((le_sup_left : A ≤ A ⊔ B) (fa p.1)) ((le_sup_right : B ≤ A ⊔ B) (gb p.2))

lemma fg_const (r : ℚ) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (algebraMap ℚ (PowerSeries ℚ) r) ∈ A := by
  refine ⟨_, fg_one_generator r, fun n => ?_⟩
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C]
  split
  · exact Algebra.subset_adjoin (Set.mem_singleton _)
  · exact zero_mem _

lemma good_algebra : ∃ S : Subalgebra ℚ (PowerSeries ℚ), ∀ f : PowerSeries ℚ,
    f ∈ S ↔ ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A := by
  let S : Subalgebra ℚ (PowerSeries ℚ) := {
    carrier := {f | ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A}
    mul_mem' := fun hf hg => fg_mul hf hg
    add_mem' := fun hf hg => fg_add hf hg
    zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using fg_const 0
    one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using fg_const 1
    algebraMap_mem' := fg_const }
  exact ⟨S,fun f => Iff.rfl⟩

lemma fg_deriv {f : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (derivative ℚ f) ∈ A := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨A,hA,fun n => ?_⟩
  rw [coeff_derivative]
  exact A.mul_mem (ha _) (A.add_mem (A.natCast_mem _) (one_mem _))

lemma fg_inv {f : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f⁻¹ ∈ A := by
  obtain ⟨A,hA,ha⟩ := hf
  let B := Algebra.adjoin ℤ ({(constantCoeff f)⁻¹} : Set ℚ)
  have h : (constantCoeff f)⁻¹ ∈ A ⊔ B :=
    (le_sup_right : B ≤ A ⊔ B) (Algebra.subset_adjoin (Set.mem_singleton _))
  refine ⟨A ⊔ B,hA.sup (fg_one_generator _),fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv]
    split
    · exact h
    · apply (A ⊔ B).mul_mem ((A ⊔ B).neg_mem h)
      apply (A ⊔ B).sum_mem
      intro x _
      split
      · exact (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) (ha x.1)) (ih x.2 ‹_›)
      · exact zero_mem _

/-- A polynomial expression in a generating space containing one belongs to a power. -/
lemma exists_power (s : Set (PowerSeries ℚ)) (h1 : 1 ∈ s)
    {f : PowerSeries ℚ} (hf : f ∈ Algebra.adjoin ℚ s) :
    ∃ n : ℕ, f ∈ (span ℚ s) ^ n := by
  have h : 1 ≤ span ℚ s := Submodule.one_le.mpr (subset_span h1)
  have mono : Monotone (fun n : ℕ => span ℚ s ^ n) := fun _ _ hle => pow_le_pow_right₀ h hle
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1,by rw [pow_one]; exact subset_span hx⟩
  | algebraMap r =>
    refine ⟨1, ?_⟩
    rw [pow_one, Algebra.algebraMap_eq_smul_one]
    exact (span ℚ s).smul_mem r (subset_span h1)
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, Submodule.add_mem _ (mono (le_max_left n m) hn)
      (mono (le_max_right n m) hm)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n+m,by rw [pow_add]; exact Submodule.mul_mem_mul hn hm⟩

lemma deriv_power (V : Submodule ℚ (PowerSeries ℚ)) (h1 : 1 ≤ V)
    {d : ℕ} (hD : ∀ y ∈ V, derivative ℚ y ∈ V ^ d) (m : ℕ) :
    ∀ y ∈ V ^ m, derivative ℚ y ∈ V ^ (m + d) := by
  induction m with
  | zero =>
    intro y hy
    rw [pow_zero, Submodule.one_eq_span] at hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp
  | succ m ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      apply Submodule.add_mem
      · have H : V^m * V^d ≤ V^(m+1+d) := by
          rw [← pow_add]; exact pow_le_pow_right₀ h1 (by omega)
        exact H (Submodule.mul_mem_mul ha (hD _ hb))
      · rw [show m + 1 + d = 1 + (m+d) by omega, pow_add, pow_one]
        exact Submodule.mul_mem_mul hb (ih _ ha)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- Taking a sufficiently large power replaces all polynomial right hand
sides at once by sums of products of two elements of the enlarged space. -/
lemma quadratic_space (s : Set (PowerSeries ℚ)) (hs : s.Finite) (h1 : 1 ∈ s)
    (hDs : ∀ x ∈ s, derivative ℚ x ∈ Algebra.adjoin ℚ s) :
    ∃ V : Submodule ℚ (PowerSeries ℚ), V.FG ∧ s ⊆ V ∧ V ≤ (Algebra.adjoin ℚ s).toSubmodule ∧
      ∀ y ∈ V, derivative ℚ y ∈ V * V := by
  classical
  let U := span ℚ s
  have hone : 1 ≤ U := Submodule.one_le.mpr (subset_span h1)
  have hpow (x : s) : ∃ n : ℕ, derivative ℚ x.val ∈ U ^ n :=
    exists_power s h1 (hDs _ x.property)
  choose d hd using hpow
  let _ := hs.fintype
  obtain ⟨k,hk⟩ := (Set.finite_range d).bddAbove
  have hD : ∀ y ∈ U, derivative ℚ y ∈ U ^ (k+1) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      have hle : d ⟨x,hx⟩ ≤ k := hk (Set.mem_range_self _)
      exact (show U ^ d ⟨x,hx⟩ ≤ U^(k+1) from pow_le_pow_right₀ hone (by omega)) (hd ⟨x,hx⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => change (derivative ℚ).toLinearMap (r • x) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  refine ⟨U ^ (k+1), (Submodule.fg_span hs).pow _, ?_, ?_, ?_⟩
  · intro x hx
    have hle : U^1 ≤ U^(k+1) := pow_le_pow_right₀ hone (by omega)
    rw [pow_one] at hle
    exact hle (subset_span hx)
  · have hU : U ≤ (Algebra.adjoin ℚ s).toSubmodule :=
      Submodule.span_le.mpr Algebra.subset_adjoin
    suffices ∀ j : ℕ, U ^ j ≤ (Algebra.adjoin ℚ s).toSubmodule from this _
    intro j
    induction j with
    | zero => rw [pow_zero]; exact Submodule.one_le.mpr (one_mem (Algebra.adjoin ℚ s))
    | succ j ih =>
      rw [pow_succ]
      exact Submodule.mul_le.mpr fun _ ha _ hb => (Algebra.adjoin ℚ s).mul_mem (ih ha) (hU hb)
  · rw [← pow_add]
    exact deriv_power U hone hD _

section
variable {ι : Type} {t : ι → PowerSeries ℚ}

lemma value_zero (p : MvPolynomial ι ℚ) :
    constantCoeff (MvPolynomial.aeval t p) = p.eval (constantCoeff ∘ t) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.eval_X]; rfl

lemma value_mem (A : Subalgebra ℚ (PowerSeries ℚ)) (ht : ∀ i, t i ∈ A)
    (p : MvPolynomial ι ℚ) : MvPolynomial.aeval t p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact A.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact A.mul_mem hp (ht i)

lemma value_deriv_mem (A : Subalgebra ℚ (PowerSeries ℚ)) (ht : ∀ i, t i ∈ A)
    (hd : ∀ i, derivative ℚ (t i) ∈ A) (p : MvPolynomial ι ℚ) :
    derivative ℚ (MvPolynomial.aeval t p) ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]; exact zero_mem _
  | add p q hp hq => rw [map_add, map_add]; exact A.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact A.add_mem (A.mul_mem (value_mem A ht p) (hd i)) (A.mul_mem (ht i) hp)

lemma to_quadratic {n : ℕ} (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n+1)) ℚ)
    (hODE : IsSolutionOfAlgebraicODE n f g) (N : ℕ) (hN : IsCoeffIntegralAdjointInvNat f N) :
    ∃ V : Submodule ℚ (PowerSeries ℚ), V.FG ∧ 1 ∈ V ∧ f ∈ V ∧
      (∀ y ∈ V, derivative ℚ y ∈ V * V) ∧
      ∀ y ∈ V, ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ i, coeff i y ∈ A := by
  let pt : Fin (n+1) → PowerSeries ℚ := Fin.cases X (fun i : Fin n => (derivative ℚ)^[i.val] f)
  obtain ⟨p,q,_,hNZ,hq⟩ := hODE
  let Q := MvPolynomial.aeval pt q
  let P := MvPolynomial.aeval pt p
  have hQ : constantCoeff Q ≠ 0 := by unfold Q; rw [value_zero]; exact hNZ
  have hn : (derivative ℚ)^[n] f = P * Q⁻¹ := by
    change (derivative ℚ)^[n] f * Q = P at hq
    rw [← hq, mul_assoc, PowerSeries.mul_inv_cancel Q hQ, mul_one]
  let s : Set (PowerSeries ℚ) := insert f (insert 1 (insert Q⁻¹ (Set.range pt)))
  have hs : s.Finite := (((Set.finite_range pt).insert _).insert _).insert _
  have hs1 : 1 ∈ s := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  let A := Algebra.adjoin ℚ s
  have hpt (i) : pt i ∈ A := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_range_self i))))
  have hi : Q⁻¹ ∈ A := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hp : P ∈ A := value_mem A hpt p
  have hDpt : ∀ i, derivative ℚ (pt i) ∈ A := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [pt, Fin.cases_zero, derivative_X]; exact one_mem _
    · simp only [pt, Fin.cases_succ, ← Function.iterate_succ_apply']
      by_cases hj : j.val.succ = n
      · rw [hj, hn]; exact A.mul_mem hp hi
      · have hk : j.val + 1 < n := by omega
        simpa only [pt, Fin.cases_succ] using hpt (Fin.succ (⟨j.val+1,hk⟩ : Fin n))
  have hDi : derivative ℚ Q⁻¹ ∈ A := by
    rw [Derivation.leibniz_of_mul_eq_one _ (PowerSeries.inv_mul_cancel Q hQ), smul_eq_mul]
    exact A.mul_mem (A.neg_mem (A.pow_mem hi _)) (value_deriv_mem A hpt hDpt q)
  have hDf : derivative ℚ f ∈ A := by
    by_cases h : n = 0
    · have e : f = P * Q⁻¹ := by simpa only [h, Function.iterate_zero_apply] using hn
      rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact A.add_mem (A.mul_mem hp hDi) (A.mul_mem hi (value_deriv_mem A hpt hDpt p))
    · have h0 : 0 < n := Nat.pos_of_ne_zero h
      simpa only [pt, Fin.cases_succ, Function.iterate_zero_apply] using
        hDpt (Fin.succ (⟨0,h0⟩ : Fin n))
  have hDs : ∀ x ∈ s, derivative ℚ x ∈ A := by
    rintro x (rfl | rfl | rfl | ⟨i,rfl⟩)
    · exact hDf
    · simp
    · exact hDi
    · exact hDpt i
  obtain ⟨V,hV,hsub,hVA,hD⟩ := quadratic_space s hs hs1 hDs
  refine ⟨V,hV,hsub hs1,hsub (Set.mem_insert _ _),hD,?_⟩
  obtain ⟨S,hS⟩ := good_algebra
  have hf : f ∈ S := (hS f).mpr ⟨ℤAdjoinInvNat N, fg_one_generator _, hN⟩
  have hptS : ∀ i, pt i ∈ S := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [pt, Fin.cases_zero]
      refine (hS X).mpr ⟨_,fg_one_generator 1,fun m => ?_⟩
      rw [coeff_X]
      split
      · exact one_mem _
      · exact zero_mem _
    · have hall (m : ℕ) : (derivative ℚ)^[m] f ∈ S := by
        induction m with
        | zero => exact hf
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          exact (hS _).mpr (fg_deriv ((hS _).mp ih))
      simpa only [pt, Fin.cases_succ] using hall j.val
  have hAS : A ≤ S := by
    apply Algebra.adjoin_le
    rintro x (rfl | rfl | rfl | ⟨i,rfl⟩)
    · exact hf
    · exact one_mem _
    · exact (hS _).mpr (fg_inv ((hS _).mp (value_mem S hptS q)))
    · exact hptS i
  exact fun y hy => (hS _).mp (hAS (hVA hy))
end

lemma normalized_generators (V : Submodule ℚ (PowerSeries ℚ)) (hV : V.FG) (h1 : 1 ∈ V)
    (f : PowerSeries ℚ) (hf : f ∈ V) :
    ∃ T : Set (PowerSeries ℚ), T.Finite ∧ 1 ∈ T ∧ f + C (1 - constantCoeff f) ∈ T ∧
      (∀ x ∈ T, constantCoeff x = 1) ∧ span ℚ T = V := by
  obtain ⟨s,hs,hsV⟩ := Submodule.fg_def.mp hV
  let shift : PowerSeries ℚ → PowerSeries ℚ := fun x => x + C (1 - constantCoeff x)
  let T := insert 1 (shift '' (insert f s))
  have hC (c : ℚ) {U : Submodule ℚ (PowerSeries ℚ)} (hU : 1 ∈ U) : C c ∈ U := by
    simpa only [Algebra.smul_def, PowerSeries.algebraMap_eq, mul_one] using U.smul_mem c hU
  refine ⟨T, ((hs.insert f).image shift).insert _, Set.mem_insert _ _,
    Set.mem_insert_of_mem _ (Set.mem_image_of_mem shift (Set.mem_insert _ _)), ?_, ?_⟩
  · rintro x (rfl | ⟨y,_,rfl⟩)
    · simp
    · simp [shift]
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x (rfl | ⟨y,hy,rfl⟩)
      · exact h1
      · apply V.add_mem _ (hC _ h1)
        rcases hy with rfl | hy
        · exact hf
        · rw [← hsV]; exact subset_span hy
    · rw [← hsV]
      apply Submodule.span_le.mpr
      intro x hx
      have hm : shift x ∈ span ℚ T := subset_span
        (Set.mem_insert_of_mem _ (Set.mem_image_of_mem shift (Set.mem_insert_of_mem _ hx)))
      have hone : 1 ∈ span ℚ T := subset_span (Set.mem_insert _ _)
      change x ∈ span ℚ T; simpa only [shift, add_sub_cancel_right] using
        (span ℚ T).sub_mem hm (hC (1 - constantCoeff x) hone)

lemma mul_ratio {T : Set (PowerSeries ℚ)} {z : PowerSeries ℚ} (hz : z ∈ T)
    {p : PowerSeries ℚ} (hp : p ∈ span ℚ T * span ℚ T) :
    p * z⁻¹ ∈ span ℚ ((T * T) * ((fun x => x⁻¹) '' T)) := by
  rw [Submodule.span_mul_span] at hp
  rw [← Submodule.span_mul_span]
  exact Submodule.mul_mem_mul hp (subset_span (Set.mem_image_of_mem _ hz))

lemma log_closed (T : Set (PowerSeries ℚ)) (h0 : ∀ x ∈ T, constantCoeff x = 1)
    (hd : ∀ x ∈ T, derivative ℚ x ∈ span ℚ T * span ℚ T) :
    let S := T * T * ((fun x => x⁻¹) '' T)
    ∀ w ∈ S, ∃ v ∈ span ℚ S, derivative ℚ w = w * v := by
  intro S w hw
  obtain ⟨u,hu,zi,hzi,rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hu
  obtain ⟨z,hz,rfl⟩ := hzi
  let D := derivative ℚ
  let L := fun t => D t * (t : PowerSeries ℚ)⁻¹
  have hunit (t) (ht : t ∈ T) : t * t⁻¹ = 1 := PowerSeries.mul_inv_cancel t (by simp [h0 t ht])
  have hD (t) (ht : t ∈ T) : t * L t = D t := by
    dsimp only [L]
    rw [mul_left_comm, hunit t ht, mul_one]
  have hi : D z⁻¹ = -(z⁻¹ * L z) := by
    rw [Derivation.leibniz_of_mul_eq_one _ (PowerSeries.inv_mul_cancel z (by simp [h0 z hz])),
      smul_eq_mul]
    dsimp only [L]
    ring
  have hmem (t) (ht : t ∈ T) : L t ∈ span ℚ S := mul_ratio ht (hd t ht)
  refine ⟨L x + L y - L z, (span ℚ S).sub_mem ((span ℚ S).add_mem
    (hmem x hx) (hmem y hy)) (hmem z hz), ?_⟩
  change D (x * y * z⁻¹) = _
  rw [D.leibniz, D.leibniz, hi, ← hD x hx, ← hD y hy]
  simp only [smul_eq_mul]
  ring

lemma normalized_system (V : Submodule ℚ (PowerSeries ℚ)) (hV : V.FG) (h1 : 1 ∈ V)
    (f : PowerSeries ℚ) (hf : f ∈ V) (hd : ∀ y ∈ V, derivative ℚ y ∈ V * V)
    (hg : ∀ y ∈ V, ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ i, coeff i y ∈ A) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → PowerSeries ℚ) (B : ι → ι → ℚ),
      (∃ i, u i = f + C (1 - constantCoeff f)) ∧
      (∀ i, constantCoeff (u i) = 1) ∧
      (∀ i, derivative ℚ (u i) = u i * ∑ j, B i j • u j) ∧
      ∀ i, ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (u i) ∈ A := by
  classical
  obtain ⟨T,hT,hT1,hfT,h0,hspan⟩ := normalized_generators V hV h1 f hf
  let S := T * T * ((fun x => x⁻¹) '' T)
  have hsub (x) (hx : x ∈ T) : x ∈ V := hspan ▸ (show x ∈ span ℚ T from subset_span hx)
  have hfS : f + C (1 - constantCoeff f) ∈ S := by
    have h := Set.mul_mem_mul (Set.mul_mem_mul hfT hT1)
      (Set.mem_image_of_mem (fun x : PowerSeries ℚ => x⁻¹) hT1)
    simpa only [mul_one, inv_one] using h
  have hfin : S.Finite := (hT.mul hT).mul (hT.image _)
  let _ := hfin.fintype
  let u : S → PowerSeries ℚ := Subtype.val
  have hlog := log_closed T h0 (by rw [hspan]; exact fun x hx => hd x (hsub x hx))
  have hB (i : S) : ∃ b : S → ℚ, derivative ℚ (u i) = u i * ∑ j, b j • u j := by
    obtain ⟨v,hv,he⟩ := hlog (u i) i.property
    have hr : Set.range u = S := Subtype.range_val
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ (v := u)).mp
      (show v ∈ span ℚ (Set.range u) by rw [hr]; exact hv)
    exact ⟨b, by rw [hb]; exact he⟩
  choose B hB' using hB
  refine ⟨S, inferInstance, u, B, ⟨⟨_,hfS⟩,rfl⟩, ?_, hB', ?_⟩
  · rintro ⟨w,hw⟩
    obtain ⟨p,hp,zi,hzi,rfl⟩ := Set.mem_mul.mp hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨z,hz,rfl⟩ := hzi
    simp [u, h0 x hx, h0 y hy, h0 z hz]
  · rintro ⟨w,hw⟩
    obtain ⟨p,hp,zi,hzi,rfl⟩ := Set.mem_mul.mp hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨z,hz,rfl⟩ := hzi
    exact fg_mul (fg_mul (hg _ (hsub _ hx)) (hg _ (hsub _ hy))) (fg_inv (hg _ (hsub _ hz)))

lemma alg_coe (p : Polynomial ℚ) :
    algebraMap (Polynomial ℚ) (PowerSeries ℚ) p = (p : PowerSeries ℚ) := by
  simp [PowerSeries.algebraMap_apply']

lemma rescale_constant (r c : ℚ) : rescale r (C c) = C c := by
  ext n
  rw [coeff_rescale, coeff_C]
  split
  · subst n; simp
  · simp

lemma poly_rescale (r : ℚ) (p : Polynomial ℚ) :
    (((Polynomial.aeval (Polynomial.C r * Polynomial.X)) p : Polynomial ℚ) : PowerSeries ℚ) =
      rescale r (p : PowerSeries ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coe_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Polynomial.algebraMap_eq, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, rescale_X, rescale_constant]

lemma algebraic_rescale (r : ℚ) (hr : r ≠ 0) {f : PowerSeries ℚ}
    (hf : IsAlgebraic (Polynomial ℚ) f) :
    IsAlgebraic (Polynomial ℚ) (rescale r f) := by
  let σ : Polynomial ℚ →+* Polynomial ℚ := (Polynomial.aeval (Polynomial.C r * Polynomial.X)).toRingHom
  have hs (p : Polynomial ℚ) :
      algebraMap (Polynomial ℚ) (PowerSeries ℚ) (σ p) =
      rescale r (algebraMap (Polynomial ℚ) (PowerSeries ℚ) p) := by
    rw [alg_coe, alg_coe]
    exact poly_rescale r p
  have hinj : Function.Injective σ := by
    intro p q he
    apply Polynomial.coe_injective ℚ
    apply PowerSeries.rescale_injective hr
    rw [← poly_rescale, ← poly_rescale]
    exact congrArg (fun z : Polynomial ℚ => (z : PowerSeries ℚ)) he
  obtain ⟨P,hP,e⟩ := hf
  have hm : P.map σ ≠ 0 := by
    rw [← Polynomial.map_zero (f := σ)]
    exact (Polynomial.map_injective σ hinj).ne hP
  refine ⟨P.map σ,hm,?_⟩
  have hh (Q : Polynomial (Polynomial ℚ)) :
      Polynomial.aeval (rescale r f) (Q.map σ) = rescale r (Polynomial.aeval f Q) := by
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hs]
  rw [hh, e, map_zero]

lemma unscale_shift {f : PowerSeries ℚ} (r c : ℚ) (hr : r ≠ 0)
    (h : IsAlgebraic (Polynomial ℚ) (rescale r (f + C c))) :
    IsAlgebraic (Polynomial ℚ) f := by
  have h' := algebraic_rescale r⁻¹ (inv_ne_zero hr) h
  rw [rescale_rescale, mul_inv_cancel₀ hr, rescale_one, RingHom.id_apply] at h'
  have hc : IsAlgebraic (Polynomial ℚ) (C c) := by
    simpa only [alg_coe, Polynomial.coe_C] using
      isAlgebraic_algebraMap (A := PowerSeries ℚ) (Polynomial.C c)
  simpa only [add_sub_cancel_right] using h'.sub hc

section
variable {ι : Type} [Fintype ι]

lemma dilate_eq (r : ℚ) (u : ι → PowerSeries ℚ) (B : ι → ι → ℚ)
    (hB : ∀ i, derivative ℚ (u i) = u i * ∑ j, B i j • u j) (i : ι) :
    derivative ℚ (rescale r (u i)) =
      rescale r (u i) * ∑ j, (r * B i j) • rescale r (u j) := by
  have eq (f : PowerSeries ℚ) :
      derivative ℚ (rescale r f) = C r * rescale r (derivative ℚ f) := by
    ext n
    rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ]
    ring
  rw [eq, hB, map_mul, map_sum, mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_eq, map_mul,
      rescale_constant, map_mul, mul_assoc]

lemma clear_matrix (B : ι → ι → ℚ) :
    ∃ (m : ℕ) (A : ι → ι → ℤ), 0 < m ∧ ∀ i j, (m : ℚ) * B i j = A i j := by
  classical
  let d := fun p : ι × ι => (B p.1 p.2).den
  let m := ∏ p, d p
  have hm : 0 < m := Finset.prod_pos fun _ _ => Rat.den_pos _
  have haux (i j : ι) : ∃ a : ℤ, (m : ℚ) * B i j = a := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (i,j))
    refine ⟨(k : ℤ) * (B i j).num, ?_⟩
    change m = (B i j).den * k at hk
    rw [hk, Nat.cast_mul, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring
  choose A hA using haux
  exact ⟨m,A,hm,hA⟩

lemma integral_factorials (u : ι → PowerSeries ℚ) (A : ι → ι → ℤ)
    (h0 : ∀ i, constantCoeff (u i) = 1)
    (hA : ∀ i, derivative ℚ (u i) = u i * ∑ j, (A i j : ℚ) • u j) :
    ∀ i (n : ℕ), ∃ z : ℤ, (n.factorial : ℚ) * coeff n (u i) = z := by
  let S := Algebra.adjoin ℤ (Set.range u)
  have hu (i : ι) : u i ∈ S := Algebra.subset_adjoin (Set.mem_range_self _)
  have hd (f) (hf : f ∈ S) : derivative ℚ f ∈ S := by
    induction hf using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [hA]
      refine S.mul_mem (hu _) (S.sum_mem fun j _ => ?_)
      rw [Algebra.smul_def, map_intCast]
      exact S.mul_mem (S.intCast_mem _) (hu _)
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | mul a b ha hb hda hdb =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact S.add_mem (S.mul_mem ha hdb) (S.mul_mem hb hda)
  have hz (f) (hf : f ∈ S) : ∃ z : ℤ, constantCoeff f = z := by
    induction hf using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact ⟨1, by rw [h0, Int.cast_one]⟩
    | algebraMap r => exact ⟨r,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨k,hk⟩ := ha
      obtain ⟨l,hl⟩ := hb
      exact ⟨k+l,by rw [map_add,hk,hl,Int.cast_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨k,hk⟩ := ha
      obtain ⟨l,hl⟩ := hb
      exact ⟨k*l,by rw [map_mul,hk,hl,Int.cast_mul]⟩
  intro i n
  rw [← constantCoeff_iterate_derivative]
  apply hz
  induction n with
  | zero => exact hu _
  | succ n ih => rw [Function.iterate_succ_apply']; exact hd _ ih
end

/-- Dilation clears denominators for finitely many sequences if the
denominators use finitely many primes and divide the index factorial. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : ι → ℕ → ℚ),
    (∀ i, ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, c i n ∈ A) →
    (∀ i (n : ℕ), ∃ z : ℤ, (n.factorial : ℚ) * c i n = z) →
    ∃ d : ℕ, 0 < d ∧ ∀ i n, ∃ z : ℤ, (d : ℚ)^n * c i n = z

/-- A matrix of integers defines a convolution recurrence starting from
the all-ones vector. If all its terms are integers, each coordinate has
an algebraic ordinary generating function. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ),
    (∀ i, a i 0 = 1) →
    (∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a i p.1 * ∑ j, A i j * a j p.2) →
    ∀ i, IsAlgebraic (Polynomial ℚ) (PowerSeries.mk fun n => (a i n : ℚ))

lemma integral_system (h : H2) {ι : Type} [Fintype ι]
    (u : ι → PowerSeries ℚ) (A : ι → ι → ℤ)
    (h0 : ∀ i, constantCoeff (u i) = 1)
    (hD : ∀ i, derivative ℚ (u i) = u i * ∑ j, (A i j : ℚ) • u j)
    (hz : ∀ i n, ∃ z : ℤ, coeff n (u i) = z) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (u i) := by
  choose a ha using hz
  have ha0 (i) : a i 0 = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [← ha, coeff_zero_eq_constantCoeff, h0, Int.cast_one]
  have recu (i) (n : ℕ) : ((n : ℤ) + 1) * a i (n+1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a i p.1 * ∑ j, A i j * a j p.2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have eq := congrArg (coeff n) (hD i)
    rw [coeff_derivative, coeff_mul, mul_comm] at eq
    simp only [map_sum, coeff_smul, smul_eq_mul, ha] at eq
    exact eq
  intro i
  have he : PowerSeries.mk (fun n => (a i n : ℚ)) = u i := by
    ext n
    rw [coeff_mk, ha]
  exact he ▸ h ι A a ha0 recu i

lemma alg_system (h₁ : H1) (h₂ : H2) {ι : Type} [Fintype ι]
    (u : ι → PowerSeries ℚ) (B : ι → ι → ℚ)
    (h0 : ∀ i, constantCoeff (u i) = 1)
    (hB : ∀ i, derivative ℚ (u i) = u i * ∑ j, B i j • u j)
    (hg : ∀ i, ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (u i) ∈ A) :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ i, IsAlgebraic (Polynomial ℚ) (rescale r (u i)) := by
  obtain ⟨m,A,hm,he⟩ := clear_matrix B
  let v := fun i => rescale (m : ℚ) (u i)
  have hv (i) : derivative ℚ (v i) = v i * ∑ j, (A i j : ℚ) • v j := by
    simpa only [v,he] using dilate_eq (m : ℚ) u B hB i
  have hv0 (i) : constantCoeff (v i) = 1 := by
    simp only [v, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]
    simpa only [coeff_zero_eq_constantCoeff] using h0 i
  have hg' (i) : ∃ S : Subalgebra ℤ ℚ, S.FG ∧ ∀ n, coeff n (v i) ∈ S := by
    obtain ⟨S,hS,hs⟩ := hg i
    refine ⟨S,hS,fun n => ?_⟩
    rw [show v i = rescale (m : ℚ) (u i) from rfl, coeff_rescale]
    exact S.mul_mem (S.pow_mem (S.natCast_mem _) _) (hs _)
  obtain ⟨d,hd,hz⟩ := h₁ ι (fun i n => coeff n (v i)) hg' (integral_factorials v A hv0 hv)
  let w := fun i => rescale (d : ℚ) (v i)
  have hw (i) : derivative ℚ (w i) = w i * ∑ j, (((d : ℤ) * A i j : ℤ) : ℚ) • w j := by
    simpa only [w,Int.cast_mul,Int.cast_natCast] using dilate_eq (d : ℚ) v (fun i j => (A i j : ℚ)) hv i
  have hw0 (i) : constantCoeff (w i) = 1 := by
    simp only [w, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]
    simpa only [coeff_zero_eq_constantCoeff] using hv0 i
  have halg := integral_system h₂ w (fun i j => (d : ℤ) * A i j) hw0 hw
    (fun i n => by simpa only [w,coeff_rescale] using hz i n)
  refine ⟨(m : ℚ) * d, by positivity, fun i => ?_⟩
  simpa only [w,v,rescale_rescale] using halg i

theorem main : H1 → H2 → type_of% @LamLitt.lam_litt.variants.integrality_implies_algebraicity := by
  intro h₁ h₂ n f g hODE N hN
  obtain ⟨V,hV,h1,hf,hd,hg⟩ := to_quadratic f g hODE N hN
  obtain ⟨ι,I,u,B,⟨i,hi⟩,h0,hB,hu⟩ := normalized_system V hV h1 f hf hd hg
  obtain ⟨r,hr,hr'⟩ := alg_system h₁ h₂ u B h0 hB hu
  exact unscale_shift r (1 - constantCoeff f) hr (by rw [← hi]; exact hr' i)

end OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R3
