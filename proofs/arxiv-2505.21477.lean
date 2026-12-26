import OMAStatements.S_arxiv_2505_21477

namespace OMA.P_arxiv_2505_21477

open OMA.S_arxiv_2505_21477 MvPolynomial QuadraticMap

section forms
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If the product of two linear forms vanishes on a subspace, one of them vanishes there. -/
lemma prod_zero (f g : V →ₗ[K] K) (W : Submodule K V) (h : ∀ v ∈ W, f v * g v = 0) : (∀ v ∈ W, f v = 0) ∨ ∀ v ∈ W, g v = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨u, hu, hu'⟩, w, hw, hw'⟩ := hc
  have h1 : g u = 0 := (mul_eq_zero.1 (h u hu)).resolve_left hu'
  have h2 : f w = 0 := (mul_eq_zero.1 (h w hw)).resolve_right hw'
  have h3 := h (u + w) (W.add_mem hu hw)
  rw [map_add, map_add, h1, h2, add_zero, zero_add] at h3
  exact (mul_ne_zero hu' hw') h3

/-- A linear form which vanishes on the kernel of f is a multiple of f. -/
lemma multiple {f g : V →ₗ[K] K} (hf : ∃ u, f u ≠ 0) (h : ∀ v, f v = 0 → g v = 0) : ∃ c, ∀ v, g v = c * f v := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨g u / f u, fun v => ?_⟩
  have h1 := h (v - (f v / f u) • u) (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
  rw [h1]
  field_simp

/-- A 2 x 2 matrix of linear forms with determinant zero has dependent rows or dependent columns, with constant coefficients. -/
lemma det_zero (a₁ a₂ b₁ b₂ : V →ₗ[K] K) (h : ∀ v, a₁ v * b₂ v - a₂ v * b₁ v = 0) :
    (∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ v, α * a₁ v + β * a₂ v = 0) ∨
    (∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ v, s * a₁ v + t * b₁ v = 0 ∧ s * a₂ v + t * b₂ v = 0) := by
  by_cases h0 : ∃ u, a₁ u ≠ 0
  · have hk : ∀ v ∈ LinearMap.ker a₁, a₂ v * b₁ v = 0 := fun v hv => by
      have h1 := h v
      rw [LinearMap.mem_ker.1 hv, zero_mul, zero_sub, neg_eq_zero] at h1
      exact h1
    rcases prod_zero a₂ b₁ _ hk with h1 | h1
    · obtain ⟨c, hc⟩ := multiple h0 fun v hv => h1 v (LinearMap.mem_ker.2 hv)
      exact Or.inl ⟨c, -1, Or.inr (by simp), fun v => by rw [hc]; ring⟩
    · obtain ⟨c, hc⟩ := multiple h0 fun v hv => h1 v (LinearMap.mem_ker.2 hv)
      have h2 := prod_zero a₁ (b₂ - c • a₂) ⊤ fun v _ => by
        have h3 := h v
        rw [hc] at h3
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linear_combination h3
      rcases h2 with h2 | h2
      · obtain ⟨u, hu⟩ := h0
        exact absurd (h2 u trivial) hu
      · refine Or.inr ⟨c, -1, Or.inr (by simp), fun v => ⟨by rw [hc]; ring, ?_⟩⟩
        have h3 := h2 v trivial
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h3
        linear_combination -h3
  · push Not at h0
    exact Or.inl ⟨1, 0, Or.inl one_ne_zero, fun v => by rw [h0]; ring⟩

end forms

section poly
variable {K : Type*} [Field K] {n : ℕ}

/-- The polynomial of a linear form. -/
noncomputable def linPoly (f : (Fin n → K) →ₗ[K] K) : MvPolynomial (Fin n) K :=
  ∑ i, C (f fun j => if i = j then 1 else 0) * X i

lemma eval_lin (f : (Fin n → K) →ₗ[K] K) (y : Fin n → K) : eval y (linPoly f) = f y := by
  rw [LinearMap.pi_apply_eq_sum_univ f y]
  simp only [linPoly, map_sum, map_mul, eval_C, eval_X, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma hom_lin (f : (Fin n → K) →ₗ[K] K) : (linPoly f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

lemma quad_poly (c : QuadraticForm K (Fin n → K)) : ∃ P : MvPolynomial (Fin n) K, P.IsHomogeneous 2 ∧ ∀ y, eval y P = c y := by
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective c
  refine ⟨∑ i, X i * linPoly (B fun j => if i = j then 1 else 0), ?_, fun y => ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    exact (isHomogeneous_X K i).mul (hom_lin _)
  · have h1 : B y y = ∑ i, y i * B (fun j => if i = j then 1 else 0) y := by
      have h2 := LinearMap.pi_apply_eq_sum_univ (B.flip y) y
      simpa only [LinearMap.flip_apply, smul_eq_mul] using h2
    rw [← hB, LinearMap.BilinMap.toQuadraticMap_apply, h1]
    simp only [map_sum, map_mul, eval_X, eval_lin]

end poly

section expand
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The value of q at a point of the line plus a vector. -/
lemma expand (q : QuadraticForm K V) {L : Submodule K V} (hL : ∀ l ∈ L, q l = 0) {e₀ e₁ : V} (h0 : e₀ ∈ L) (h1 : e₁ ∈ L) (s t : K) (w : V) :
    q (s • e₀ + t • e₁ + w) = s * polar q e₀ w + t * polar q e₁ w + q w := by
  have h2 : q (s • e₀ + t • e₁) = 0 := hL _ (L.add_mem (L.smul_mem s h0) (L.smul_mem t h1))
  have h3 : polar q (s • e₀ + t • e₁) w = s * polar q e₀ w + t * polar q e₁ w := by
    rw [polar_add_left, polar_smul_left, polar_smul_left, smul_eq_mul, smul_eq_mul]
  have h4 : polar q (s • e₀ + t • e₁) w = q (s • e₀ + t • e₁ + w) - q (s • e₀ + t • e₁) - q w := rfl
  rw [h2, h3] at h4
  linear_combination -h4

lemma polar_line (q : QuadraticForm K V) {L : Submodule K V} (hL : ∀ l ∈ L, q l = 0) {l l' : V} (h : l ∈ L) (h' : l' ∈ L) :
    polar q l l' = 0 := by
  unfold polar
  rw [hL _ (L.add_mem h h'), hL _ h, hL _ h']
  simp

end expand

end OMA.P_arxiv_2505_21477

open OMA.S_arxiv_2505_21477 OMA.P_arxiv_2505_21477 MvPolynomial QuadraticMap in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21477.main := by
  intro K _ n q₁ q₂ L hdim hX hS
  have hL1 : ∀ l ∈ L, q₁ l = 0 := fun l hl => (hX l hl).1
  have hL2 : ∀ l ∈ L, q₂ l = 0 := fun l hl => (hX l hl).2
  -- the projection from L
  have hq : Module.finrank K ((Fin (n + 2) → K) ⧸ L) = Module.finrank K (Fin n → K) := by
    have h1 := L.finrank_quotient_add_finrank
    rw [hdim, Module.finrank_fin_fun] at h1
    rw [Module.finrank_fin_fun]
    omega
  let E := LinearEquiv.ofFinrankEq ((Fin (n + 2) → K) ⧸ L) (Fin n → K) hq
  let p : (Fin (n + 2) → K) →ₗ[K] (Fin n → K) := E.toLinearMap ∘ₗ L.mkQ
  have hker : LinearMap.ker p = L := by
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  have hsurj : Function.Surjective p := E.surjective.comp L.mkQ_surjective
  obtain ⟨j, hj⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hj' : ∀ y, p (j y) = y := fun y => LinearMap.congr_fun hj y
  -- a basis of the line
  let b := Module.finBasisOfFinrankEq K L hdim
  set e₀ : Fin (n + 2) → K := (b 0 : Fin (n + 2) → K) with he0
  set e₁ : Fin (n + 2) → K := (b 1 : Fin (n + 2) → K) with he1
  have m0 : e₀ ∈ L := (b 0).2
  have m1 : e₁ ∈ L := (b 1).2
  have hspan : ∀ l ∈ L, ∃ s t : K, l = s • e₀ + t • e₁ := by
    intro l hl
    refine ⟨b.repr ⟨l, hl⟩ 0, b.repr ⟨l, hl⟩ 1, ?_⟩
    have h1 := congrArg Subtype.val (b.sum_repr ⟨l, hl⟩)
    rw [Fin.sum_univ_two] at h1
    exact h1.symm
  have hind : ∀ s t : K, s • e₀ + t • e₁ = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    have h1 := Fintype.linearIndependent_iff.1 b.linearIndependent ![s, t] (by
      rw [Fin.sum_univ_two]
      exact Subtype.ext h)
    exact ⟨h1 0, h1 1⟩
  have hdec : ∀ v, ∃ s t : K, v = s • e₀ + t • e₁ + j (p v) := by
    intro v
    obtain ⟨s, t, h⟩ := hspan (v - j (p v)) (by rw [← hker, LinearMap.mem_ker, map_sub, hj', sub_self])
    exact ⟨s, t, by rw [← h, sub_add_cancel]⟩
  -- the linear and quadratic forms in the equations
  let A₁ := q₁.polarBilin e₀
  let B₁ := q₁.polarBilin e₁
  let A₂ := q₂.polarBilin e₀
  let B₂ := q₂.polarBilin e₁
  obtain ⟨P₁, hP1, eP1⟩ := quad_poly (q₁.comp j)
  obtain ⟨P₂, hP2, eP2⟩ := quad_poly (q₂.comp j)
  let a₁ := linPoly (A₁ ∘ₗ j)
  let b₁ := linPoly (B₁ ∘ₗ j)
  let a₂ := linPoly (A₂ ∘ₗ j)
  let b₂ := linPoly (B₂ ∘ₗ j)
  have ea1 : ∀ y, eval y a₁ = polar q₁ e₀ (j y) := fun y => eval_lin _ y
  have eb1 : ∀ y, eval y b₁ = polar q₁ e₁ (j y) := fun y => eval_lin _ y
  have ea2 : ∀ y, eval y a₂ = polar q₂ e₀ (j y) := fun y => eval_lin _ y
  have eb2 : ∀ y, eval y b₂ = polar q₂ e₁ (j y) := fun y => eval_lin _ y
  have eP1' : ∀ y, eval y P₁ = q₁ (j y) := eP1
  have eP2' : ∀ y, eval y P₂ = q₂ (j y) := eP2
  let D := a₁ * b₂ - a₂ * b₁
  let N₀ := P₂ * b₁ - P₁ * b₂
  let N₁ := P₁ * a₂ - P₂ * a₁
  let F : Fin (n + 2) → MvPolynomial (Fin n) K := fun i =>
    N₀ * C (e₀ i) + N₁ * C (e₁ i) + D * linPoly (LinearMap.proj i ∘ₗ j)
  have hD : D.IsHomogeneous 2 := ((hom_lin _).mul (hom_lin _)).sub ((hom_lin _).mul (hom_lin _))
  have hF : ∀ y, polyMap F y = eval y N₀ • e₀ + eval y N₁ • e₁ + eval y D • j y := by
    intro y
    funext i
    simp only [polyMap, F, map_add, map_mul, eval_C, eval_lin, LinearMap.comp_apply, LinearMap.proj_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have p0 : p e₀ = 0 := by rw [← LinearMap.mem_ker, hker]; exact m0
  have p1 : p e₁ = 0 := by rw [← LinearMap.mem_ker, hker]; exact m1
  refine ⟨p, F, D, hker, hsurj, fun i => ?_, hD, ?_, fun y => ⟨?_, ?_, ?_⟩, fun v h1 h2 => ?_⟩
  · refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) (hD.mul (hom_lin _))
    · exact ((hP2.mul (hom_lin _)).sub (hP1.mul (hom_lin _))).mul (isHomogeneous_C _ _)
    · exact ((hP1.mul (hom_lin _)).sub (hP2.mul (hom_lin _))).mul (isHomogeneous_C _ _)
  · -- the determinant is not zero, because X is smooth along L
    by_contra hc
    push Not at hc
    have key : ∀ v, A₁ v * B₂ v - A₂ v * B₁ v = 0 := by
      intro v
      obtain ⟨s, t, hv⟩ := hdec v
      have r : ∀ (q : QuadraticForm K (Fin (n + 2) → K)), (∀ l ∈ L, q l = 0) → ∀ e ∈ L, q.polarBilin e v = polar q e (j (p v)) := by
        intro q hq e he
        have h3 : q.polarBilin e (s • e₀ + t • e₁ + j (p v)) = polar q e (j (p v)) := by
          rw [map_add]
          have h4 : q.polarBilin e (s • e₀ + t • e₁) = 0 := polar_line q hq he (L.add_mem (L.smul_mem s m0) (L.smul_mem t m1))
          rw [h4, zero_add]
          rfl
        rwa [← hv] at h3
      have h3 := hc (p v)
      simp only [D, map_sub, map_mul, ea1, ea2, eb1, eb2] at h3
      simp only [A₁, A₂, B₁, B₂]
      rw [r q₁ hL1 _ m0, r q₁ hL1 _ m1, r q₂ hL2 _ m0, r q₂ hL2 _ m1]
      exact h3
    rcases det_zero A₁ A₂ B₁ B₂ key with ⟨α, β, h3, h4⟩ | ⟨s, t, h3, h4⟩
    · have hne : e₀ ≠ 0 := fun h => by
        have := hind 1 0 (by rw [h]; simp)
        exact one_ne_zero this.1
      obtain ⟨h5, h6⟩ := hS e₀ m0 hne α β h4
      rcases h3 with h3 | h3
      · exact h3 h5
      · exact h3 h6
    · have hne : s • e₀ + t • e₁ ≠ 0 := fun h => by
        obtain ⟨h5, h6⟩ := hind s t h
        rcases h3 with h3 | h3
        · exact h3 h5
        · exact h3 h6
      have h7 := hS _ (L.add_mem (L.smul_mem s m0) (L.smul_mem t m1)) hne 1 0 fun w => by
        have h8 : s * polar q₁ e₀ w + t * polar q₁ e₁ w = 0 := (h4 w).1
        rw [polar_add_left, polar_smul_left, polar_smul_left, smul_eq_mul, smul_eq_mul, h8]
        ring
      exact one_ne_zero h7.1
  · rw [hF, expand q₁ hL1 m0 m1, polar_smul_right, polar_smul_right, QuadraticMap.map_smul]
    simp only [N₀, N₁, D, map_sub, map_mul, ea1, ea2, eb1, eb2, eP1', eP2', smul_eq_mul]
    ring
  · rw [hF, expand q₂ hL2 m0 m1, polar_smul_right, polar_smul_right, QuadraticMap.map_smul]
    simp only [N₀, N₁, D, map_sub, map_mul, ea1, ea2, eb1, eb2, eP1', eP2', smul_eq_mul]
    ring
  · rw [hF, map_add, map_add, map_smul, map_smul, map_smul, p0, p1, hj']
    simp
  · obtain ⟨s, t, hv⟩ := hdec v
    have h3 := expand q₁ hL1 m0 m1 s t (j (p v))
    have h4 := expand q₂ hL2 m0 m1 s t (j (p v))
    rw [← hv, h1] at h3
    rw [← hv, h2] at h4
    have h5 : eval (p v) N₀ = eval (p v) D * s := by
      simp only [N₀, D, map_sub, map_mul, ea1, ea2, eb1, eb2, eP1', eP2']
      linear_combination (polar q₂ e₁ (j (p v))) * h3 - (polar q₁ e₁ (j (p v))) * h4
    have h6 : eval (p v) N₁ = eval (p v) D * t := by
      simp only [N₁, D, map_sub, map_mul, ea1, ea2, eb1, eb2, eP1', eP2']
      linear_combination (polar q₁ e₀ (j (p v))) * h4 - (polar q₂ e₀ (j (p v))) * h3
    rw [hF, h5, h6, mul_smul, mul_smul, ← smul_add, ← smul_add, ← hv]
