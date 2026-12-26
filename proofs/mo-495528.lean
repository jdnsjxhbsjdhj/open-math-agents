import OMAStatements.S_mo_495528

open OMA.S_mo_495528
open WeierstrassCurve WeierstrassCurve.Affine

namespace TOR

/-- Duplication in the coordinates `u = 2y + a₁x + a₃`, `s = 2ℓ + a₁`. -/
theorem dbl (W : WeierstrassCurve ℚ) {x y x' y' : ℚ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'}
    (hd : Point.some x y h + Point.some x y h = Point.some x' y' h') :
    ∃ s : ℚ, 2 * y + W.a₁ * x + W.a₃ ≠ 0 ∧
      s * (2 * y + W.a₁ * x + W.a₃) = 6 * x ^ 2 + W.b₂ * x + W.b₄ ∧
      4 * x' = s ^ 2 - W.b₂ - 8 * x := by
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    rw [Point.add_self_of_Y_eq hy] at hd
    exact Point.some_ne_zero h' hd.symm
  have hu : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0
    apply hy
    simp only [negY]
    linarith
  have hyu : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
    simp only [negY]; ring
  rw [Point.add_self_of_Y_ne hy] at hd
  have hx : W.toAffine.addX x x (W.toAffine.slope x x y y) = x' := by
    injection hd
  have hl := slope_of_Y_ne (W := W.toAffine) (rfl : x = x) hy
  rw [hyu] at hl
  generalize W.toAffine.slope x x y y = l at hx hl
  have hl' : l * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [hl]; exact div_mul_cancel₀ _ hu
  refine ⟨2 * l + W.a₁, hu, ?_, ?_⟩
  · simp only [b₂, b₄]
    linear_combination 2 * hl'
  · rw [← hx]
    simp only [b₂, addX]
    ring

theorem eqn (W : WeierstrassCurve ℚ) {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  have h1 := (equation_iff _ _).1 h.1
  simp only [b₂, b₄, b₆]
  linear_combination 4 * h1

theorem two_u (W : WeierstrassCurve ℚ) {x y : ℚ} {h : W.toAffine.Nonsingular x y}
    (h2 : 2 • Point.some x y h = 0) : 2 * y + W.a₁ * x + W.a₃ = 0 := by
  by_contra hu
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    apply hu
    simp only [negY] at hy
    linarith
  rw [two_nsmul, Point.add_self_of_Y_ne hy] at h2
  exact Point.some_ne_zero _ h2

theorem flex_aux (b2 b4 b6 x1 u1 s1 x2 u2 s2 : ℚ)
    (e1 : u1 ^ 2 = 4 * x1 ^ 3 + b2 * x1 ^ 2 + 2 * b4 * x1 + b6)
    (e2 : u2 ^ 2 = 4 * x2 ^ 3 + b2 * x2 ^ 2 + 2 * b4 * x2 + b6)
    (t1 : s1 * u1 = 6 * x1 ^ 2 + b2 * x1 + b4) (t2 : s2 * u2 = 6 * x2 ^ 2 + b2 * x2 + b4)
    (r1 : s1 ^ 2 = b2 + 12 * x1) (r2 : s2 ^ 2 = b2 + 12 * x2) : ¬ x1 < x2 := by
  intro hlt
  obtain ⟨d, rfl⟩ : ∃ d, x2 = x1 + d := ⟨x2 - x1, by ring⟩
  have hd : 0 < d := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = u1 + s1 * d := ⟨_, rfl⟩
  have h1 : u2 ^ 2 = w ^ 2 + 4 * d ^ 3 := by
    rw [hw]; linear_combination e2 - e1 - 2 * d * t1 - d ^ 2 * r1
  have h2 : s2 * u2 = s1 * w + 6 * d ^ 2 := by
    rw [hw]; linear_combination t2 - t1 - d * r1
  have h3 : s2 ^ 2 = s1 ^ 2 + 12 * d := by linear_combination r2 - r1
  have h4 : (s1 * w + 6 * d ^ 2) ^ 2 = (s1 ^ 2 + 12 * d) * (w ^ 2 + 4 * d ^ 3) := by
    rw [← h1, ← h2, ← h3]; ring
  have h5 : d * (3 * (w - s1 * d / 2) ^ 2 + s1 ^ 2 * d ^ 2 / 4 + 3 * d ^ 3) = 0 := by
    linear_combination (-1 / 4) * h4
  have h6 : 0 < 3 * (w - s1 * d / 2) ^ 2 + s1 ^ 2 * d ^ 2 / 4 + 3 * d ^ 3 := by positivity
  exact absurd h5 (mul_pos hd h6).ne'

theorem half_aux (b2 b4 b6 x u s e x' : ℚ)
    (e1 : u ^ 2 = 4 * x ^ 3 + b2 * x ^ 2 + 2 * b4 * x + b6)
    (e2 : 0 = 4 * e ^ 3 + b2 * e ^ 2 + 2 * b4 * e + b6)
    (hu : u ≠ 0) (t : s * u = 6 * x ^ 2 + b2 * x + b4) (r : 4 * x' = s ^ 2 - b2 - 8 * x) :
    e ≤ x' := by
  have hu2 : 0 < u ^ 2 := by positivity
  have key : 4 * (x' - e) * u ^ 2 =
      (2 * (x - e) ^ 2 - (6 * e ^ 2 + b2 * e + b4)) ^ 2 := by
    linear_combination u ^ 2 * r + (s * u + 6 * x ^ 2 + b2 * x + b4) * t
      - (b2 + 8 * x + 4 * e) * e1 + (4 * e + b2 + 8 * x) * e2
  by_contra hlt
  push Not at hlt
  have h1 : 4 * (x' - e) * u ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) hu2
  have h2 := sq_nonneg (2 * (x - e) ^ 2 - (6 * e ^ 2 + b2 * e + b4))
  linarith

theorem two_tors (W : WeierstrassCurve ℚ) :
    {P : W.toAffine.Point | 2 • P = 0}.Finite ∧
      {P : W.toAffine.Point | 2 • P = 0}.ncard ≤ 4 := by
  classical
  let F : Polynomial ℚ := (⟨4, W.b₂, 2 * W.b₄, W.b₆⟩ : Cubic ℚ).toPoly
  have hF0 : F ≠ 0 := Cubic.ne_zero_of_a_ne_zero (by norm_num)
  have hdeg : F.natDegree = 3 := Cubic.natDegree_of_a_ne_zero (by norm_num)
  let φ : W.toAffine.Point → Option ℚ := fun P => match P with
    | .zero => none
    | .some x _ _ => some x
  let T : Finset (Option ℚ) := insert none (F.roots.toFinset.image some)
  have hT : T.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := (Finset.card_image_le (s := F.roots.toFinset) (f := (some : ℚ → Option ℚ)))
    have h2 := Multiset.toFinset_card_le F.roots
    have h3 := Polynomial.card_roots' F
    omega
  have hmaps : ∀ P ∈ {P : W.toAffine.Point | 2 • P = 0}, φ P ∈ (T : Set (Option ℚ)) := by
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · simp [φ, T]
    · have hu := two_u W hP
      have he := eqn W h
      have hroot : x ∈ F.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot.def]
        simp only [F, Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [hu] at he
        linarith
      simp only [T, φ, Finset.coe_insert, Set.mem_insert_iff]
      right
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hroot)
  have hinj : Set.InjOn φ {P : W.toAffine.Point | 2 • P = 0} := by
    intro P hP Q hQ hPQ
    rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
    · rfl
    · simp [φ] at hPQ
    · simp [φ] at hPQ
    · have hx : x = x' := by simpa [φ] using hPQ
      subst hx
      have h1 := two_u W hP
      have h2 := two_u W hQ
      have hy : y = y' := by linarith
      subst hy
      rfl
  refine ⟨Set.Finite.of_finite_image (T.finite_toSet.subset ?_) hinj, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact hmaps P hP
  · have h1 := Set.ncard_le_ncard_of_injOn φ hmaps hinj T.finite_toSet
    rw [Set.ncard_coe_finset] at h1
    omega

theorem three_data (W : WeierstrassCurve ℚ) {x y : ℚ} {h : W.toAffine.Nonsingular x y}
    (h3 : 3 • Point.some x y h = 0) : ∃ s : ℚ,
      s * (2 * y + W.a₁ * x + W.a₃) = 6 * x ^ 2 + W.b₂ * x + W.b₄ ∧ s ^ 2 = W.b₂ + 12 * x := by
  have h1 : Point.some x y h + Point.some x y h = -Point.some x y h := by
    rw [eq_neg_iff_add_eq_zero, ← h3]
    abel
  rw [Point.neg_some] at h1
  obtain ⟨s, -, hs, hx⟩ := dbl W h1
  exact ⟨s, hs, by linarith⟩

theorem three_tors (W : WeierstrassCurve ℚ) :
    {P : W.toAffine.Point | 3 • P = 0}.Finite ∧
      {P : W.toAffine.Point | 3 • P = 0}.ncard ≤ 3 := by
  classical
  by_cases hall : ∀ P : W.toAffine.Point, 3 • P = 0 → P = 0
  · have hsub : {P : W.toAffine.Point | 3 • P = 0} ⊆ {0} := fun P hP => hall P hP
    refine ⟨(Set.finite_singleton _).subset hsub, ?_⟩
    have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
    rw [Set.ncard_singleton] at this
    omega
  · push Not at hall
    obtain ⟨P, hP, hP0⟩ := hall
    have hsub : {Q : W.toAffine.Point | 3 • Q = 0} ⊆ (({0, P, -P} : Finset W.toAffine.Point) :
        Set W.toAffine.Point) := by
      intro Q hQ
      rcases P with _ | ⟨x, y, h⟩
      · exact absurd rfl hP0
      rcases Q with _ | ⟨x', y', h'⟩
      · simp only [Finset.coe_insert, Set.mem_insert_iff]
        exact Or.inl rfl
      obtain ⟨s, hs, hs2⟩ := three_data W hP
      obtain ⟨s', hs', hs2'⟩ := three_data W hQ
      have hx : x' = x := by
        rcases lt_trichotomy x' x with hlt | heq | hlt
        · exact absurd hlt (flex_aux _ _ _ _ _ _ _ _ _ (eqn W h') (eqn W h) hs' hs hs2' hs2)
        · exact heq
        · exact absurd hlt (flex_aux _ _ _ _ _ _ _ _ _ (eqn W h) (eqn W h') hs hs' hs2 hs2')
      have := Point.X_eq_iff (h₁ := h') (h₂ := h) |>.1 hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact Or.inr this
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    exact h1.trans Finset.card_le_three

theorem doubles (W : WeierstrassCurve ℚ) :
    {Q : W.toAffine.Point | 2 • Q = 0 ∧ ∃ P : W.toAffine.Point, 2 • P = Q}.Finite ∧
      {Q : W.toAffine.Point | 2 • Q = 0 ∧ ∃ P : W.toAffine.Point, 2 • P = Q}.ncard ≤ 2 := by
  classical
  set J := {Q : W.toAffine.Point | 2 • Q = 0 ∧ ∃ P : W.toAffine.Point, 2 • P = Q} with hJ
  have hle : ∀ {x y x' y' : ℚ} {h : W.toAffine.Nonsingular x y}
      {h' : W.toAffine.Nonsingular x' y'}, Point.some x y h ∈ J → Point.some x' y' h' ∈ J →
      x' ≤ x := by
    intro x y x' y' h h' hQ hQ'
    obtain ⟨-, P, hP⟩ := hQ
    rcases P with _ | ⟨a, b, hab⟩
    · exfalso
      have h0 : (2 : ℕ) • (Point.zero : W.toAffine.Point) = 0 := by
        change (2 : ℕ) • (0 : W.toAffine.Point) = 0
        exact nsmul_zero 2
      rw [h0] at hP
      exact Point.some_ne_zero h hP.symm
    · rw [two_nsmul] at hP
      obtain ⟨s, hu, hs, hx⟩ := dbl W hP
      have he := eqn W h'
      rw [two_u W hQ'.1] at he
      exact half_aux W.b₂ W.b₄ W.b₆ a _ s x' x (eqn W hab) (by linarith) hu hs hx
  by_cases hall : ∀ Q ∈ J, Q = 0
  · have hsub : J ⊆ {0} := fun P hP => hall P hP
    refine ⟨(Set.finite_singleton _).subset hsub, ?_⟩
    have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
    rw [Set.ncard_singleton] at this
    omega
  · push Not at hall
    obtain ⟨T, hT, hT0⟩ := hall
    have hsub : J ⊆ (({0, T} : Finset W.toAffine.Point) : Set W.toAffine.Point) := by
      intro Q hQ
      rcases T with _ | ⟨x, y, h⟩
      · exact absurd rfl hT0
      rcases Q with _ | ⟨x', y', h'⟩
      · simp only [Finset.coe_insert, Set.mem_insert_iff]
        exact Or.inl rfl
      have hx : x = x' := le_antisymm (hle hQ hT) (hle hT hQ)
      subst hx
      have h1 := two_u W hT.1
      have h2 := two_u W hQ.1
      have hy : y = y' := by linarith
      subst hy
      simp
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    exact h1.trans Finset.card_le_two

theorem step {G : Type} [AddCommGroup G] (m : ℕ) (S J S' : Set G) (hS : S.Finite) (hJ : J.Finite)
    (h1 : ∀ P ∈ S', m • P ∈ J) (h2 : ∀ P : G, m • P = 0 → P ∈ S) :
    S'.Finite ∧ S'.ncard ≤ S.ncard * J.ncard := by
  classical
  have hg : ∀ j : G, ∃ g : G, (∃ P : G, m • P = j) → m • g = j := by
    intro j
    by_cases h : ∃ P : G, m • P = j
    · obtain ⟨P, hP⟩ := h
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hg
  have hsub : S' ⊆ (fun q : G × G => q.1 + g q.2) '' (S ×ˢ J) := by
    intro P hP
    refine ⟨(P - g (m • P), m • P), ⟨h2 _ ?_, h1 P hP⟩, ?_⟩
    · rw [smul_sub, hg (m • P) ⟨P, rfl⟩, sub_self]
    · simp
  have hfin := (hS.prod hJ)
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (hfin.image _)).trans ?_
  refine (Set.ncard_image_le hfin).trans ?_
  rw [Set.ncard_prod]

theorem zero_case (W : WeierstrassCurve ℚ) :
    (torsionPoints W 1).Finite ∧ (torsionPoints W 1).ncard ≤ 1 := by
  have h : torsionPoints W 1 = {0} := by
    ext P
    simp [torsionPoints]
  rw [h]
  exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]⟩

end TOR

theorem OMA.solution : type_of% @OMA.S_mo_495528.main := by
  intro W _ n
  constructor
  · rcases n with _ | n
    · have := TOR.zero_case W
      rw [pow_zero]
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    induction n with
    | zero => exact TOR.two_tors W
    | succ n ih =>
      have hJ := TOR.doubles W
      have h := TOR.step (2 ^ (n + 1)) (torsionPoints W (2 ^ (n + 1))) _
        (torsionPoints W (2 ^ (n + 1 + 1))) ih.1 hJ.1 ?_ (fun P hP => hP)
      · refine ⟨h.1, h.2.trans ?_⟩
        calc _ ≤ 2 ^ (n + 1 + 1) * 2 := Nat.mul_le_mul ih.2 hJ.2
          _ = 2 ^ (n + 1 + 1 + 1) := (pow_succ _ _).symm
      · intro P hP
        have hP' : 2 ^ (n + 1 + 1) • P = 0 := hP
        refine ⟨?_, 2 ^ n • P, ?_⟩
        · rw [← mul_smul, ← pow_succ']; exact hP'
        · rw [← mul_smul, ← pow_succ']
  · induction n with
    | zero =>
      have := TOR.zero_case W
      rw [pow_zero]
      exact this
    | succ n ih =>
      have hJ := TOR.three_tors W
      have h := TOR.step (3 ^ n) (torsionPoints W (3 ^ n)) _
        (torsionPoints W (3 ^ (n + 1))) ih.1 hJ.1 ?_ (fun P hP => hP)
      · refine ⟨h.1, h.2.trans ?_⟩
        calc _ ≤ 3 ^ n * 3 := Nat.mul_le_mul ih.2 hJ.2
          _ = 3 ^ (n + 1) := (pow_succ _ _).symm
      · intro P hP
        have hP' : 3 ^ (n + 1) • P = 0 := hP
        change 3 • (3 ^ n • P) = 0
        rw [← mul_smul, ← pow_succ']; exact hP'
