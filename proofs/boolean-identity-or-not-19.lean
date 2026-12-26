import OMAStatements.S_boolean_identity_or_not_19

open OMA.S_boolean_identity_or_not_19

private theorem eval_eq_of_not_hasVar0 :
    ∀ (t : OrNotTerm), ¬ hasVar 0 t →
      ∀ (ρ₁ ρ₂ : Nat → Bool), (∀ v, v ≠ 0 → ρ₁ v = ρ₂ v) →
      eval boolAlg ρ₁ t = eval boolAlg ρ₂ t
  | .var w, h, ρ₁, ρ₂, hρ => hρ w h
  | .neg u, h, ρ₁, ρ₂, hρ => by
    simp only [eval]
    rw [eval_eq_of_not_hasVar0 u h ρ₁ ρ₂ hρ]
  | .or u v, h, ρ₁, ρ₂, hρ => by
    simp only [hasVar, not_or] at h
    simp only [eval]
    rw [eval_eq_of_not_hasVar0 u h.1 ρ₁ ρ₂ hρ, eval_eq_of_not_hasVar0 v h.2 ρ₁ ρ₂ hρ]

private theorem must_have_var0 (t : OrNotTerm) (h : isSingleBooleanAxiom t) : hasVar 0 t := by
  by_cases hv : hasVar 0 t
  · exact hv
  · exfalso
    let ρ₁ : Nat → Bool := fun _ => false
    let ρ₂ : Nat → Bool := fun v => if v = 0 then true else false
    have hρ : ∀ v, v ≠ 0 → ρ₁ v = ρ₂ v := by
      intro v hne
      simp [ρ₁, ρ₂, hne]
    have heq := eval_eq_of_not_hasVar0 t hv ρ₁ ρ₂ hρ
    have h1 := h.1 ρ₁
    have h2 := h.1 ρ₂
    rw [h1, h2] at heq
    simp [ρ₁, ρ₂] at heq

private def constNegAlg : OrNotAlg where
  carrier := Bool
  neg := fun _ => true
  or := Bool.or

private theorem eval_constNeg_of_not_hasNeg :
    ∀ (t : OrNotTerm), ¬ hasNeg t →
      ∀ ρ : Nat → Bool, eval constNegAlg ρ t = eval boolAlg ρ t
  | .var _, _, _ => rfl
  | .neg _, h, _ => False.elim (h trivial)
  | .or u v, h, ρ => by
    simp only [hasNeg, not_or] at h
    change Bool.or (eval constNegAlg ρ u) (eval constNegAlg ρ v) =
      Bool.or (eval boolAlg ρ u) (eval boolAlg ρ v)
    rw [eval_constNeg_of_not_hasNeg u h.1 ρ, eval_constNeg_of_not_hasNeg v h.2 ρ]

private theorem must_have_neg (t : OrNotTerm) (h : isSingleBooleanAxiom t) : hasNeg t := by
  by_cases hn : hasNeg t
  · exact hn
  · exfalso
    have hsat : satisfies constNegAlg t := by
      intro ρ
      rw [eval_constNeg_of_not_hasNeg t hn ρ]
      exact h.1 ρ
    have hdneg := (h.2 constNegAlg hsat).1 false
    simp [constNegAlg] at hdneg

private def leftProjAlg : OrNotAlg where
  carrier := Bool
  neg := Bool.not
  or := fun x _ => x

private theorem eval_leftProj_of_not_hasOr :
    ∀ (t : OrNotTerm), ¬ hasOr t →
      ∀ ρ : Nat → Bool, eval leftProjAlg ρ t = eval boolAlg ρ t
  | .var _, _, _ => rfl
  | .neg u, h, ρ => by
    change Bool.not (eval leftProjAlg ρ u) = Bool.not (eval boolAlg ρ u)
    rw [eval_leftProj_of_not_hasOr u h ρ]
  | .or _ _, h, _ => False.elim (h trivial)

private theorem must_have_or (t : OrNotTerm) (h : isSingleBooleanAxiom t) : hasOr t := by
  by_cases ho : hasOr t
  · exact ho
  · exfalso
    have hsat : satisfies leftProjAlg t := by
      intro ρ
      rw [eval_leftProj_of_not_hasOr t ho ρ]
      exact h.1 ρ
    have hcomm := (h.2 leftProjAlg hsat).2 false true
    simp [leftProjAlg] at hcomm

private abbrev B3 := Bool × Bool × Bool

private def b3Neg (x : B3) : B3 := (!x.1, !x.2.1, !x.2.2)

private def b3Or (x y : B3) : B3 := (x.1 || y.1, x.2.1 || y.2.1, x.2.2 || y.2.2)

private def stdB3Alg : OrNotAlg where
  carrier := B3
  neg := b3Neg
  or := b3Or

private def x0B3 : B3 := (true, false, false)
private def y0B3 : B3 := (false, true, false)

private def badB3Alg : OrNotAlg where
  carrier := B3
  neg := b3Neg
  or := fun x y => if x == x0B3 && y == y0B3 then (false, false, false) else b3Or x y

private def inSub1 (a z : B3) : Prop :=
  z = a ∨ z = b3Neg a ∨ z = (false, false, false) ∨ z = (true, true, true)

private theorem inSub1_neg (a z : B3) (hz : inSub1 a z) : inSub1 a (b3Neg z) := by
  rcases a with ⟨a1, a2, a3⟩
  rcases z with ⟨z1, z2, z3⟩
  unfold inSub1 b3Neg at *
  cases a1 <;> cases a2 <;> cases a3 <;> cases z1 <;> cases z2 <;> cases z3 <;>
    simp at hz ⊢

private theorem inSub1_or_eq (a u v : B3) (hu : inSub1 a u) (hv : inSub1 a v) :
    badB3Alg.or u v = b3Or u v ∧ inSub1 a (b3Or u v) := by
  rcases a with ⟨a1, a2, a3⟩
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  unfold inSub1 badB3Alg b3Or b3Neg x0B3 y0B3 at *
  cases a1 <;> cases a2 <;> cases a3 <;>
    cases u1 <;> cases u2 <;> cases u3 <;>
    cases v1 <;> cases v2 <;> cases v3 <;>
    simp at hu hv ⊢

private theorem eval_badB3_of_only_var0 :
    ∀ (t : OrNotTerm), ¬ hasOtherVar 0 t →
      ∀ (ρ : Nat → B3),
        eval badB3Alg ρ t = eval stdB3Alg ρ t ∧ inSub1 (ρ 0) (eval stdB3Alg ρ t)
  | .var w, h, ρ => by
    have hw : w = 0 := by
      by_cases h0 : w = 0
      · exact h0
      · exact False.elim (h h0)
    subst hw
    exact ⟨rfl, Or.inl rfl⟩
  | .neg u, h, ρ => by
    have ih := eval_badB3_of_only_var0 u h ρ
    refine ⟨?_, inSub1_neg (ρ 0) _ ih.2⟩
    change b3Neg (eval badB3Alg ρ u) = b3Neg (eval stdB3Alg ρ u)
    rw [ih.1]
  | .or u v, h, ρ => by
    simp only [hasOtherVar, not_or] at h
    have ihu := eval_badB3_of_only_var0 u h.1 ρ
    have ihv := eval_badB3_of_only_var0 v h.2 ρ
    have hstep := inSub1_or_eq (ρ 0) (eval stdB3Alg ρ u) (eval stdB3Alg ρ v) ihu.2 ihv.2
    refine ⟨?_, hstep.2⟩
    simp only [eval]
    rw [ihu.1, ihv.1]
    exact hstep.1

private theorem eval_stdB3_coords :
    ∀ (t : OrNotTerm) (ρ : Nat → B3),
      eval stdB3Alg ρ t =
        (eval boolAlg (fun v => (ρ v).1) t,
         eval boolAlg (fun v => (ρ v).2.1) t,
         eval boolAlg (fun v => (ρ v).2.2) t)
  | .var _, _ => rfl
  | .neg u, ρ => by
    change b3Neg (eval stdB3Alg ρ u) =
      (Bool.not (eval boolAlg (fun v => (ρ v).1) u),
       Bool.not (eval boolAlg (fun v => (ρ v).2.1) u),
       Bool.not (eval boolAlg (fun v => (ρ v).2.2) u))
    rw [eval_stdB3_coords u ρ]
    rfl
  | .or u v, ρ => by
    change b3Or (eval stdB3Alg ρ u) (eval stdB3Alg ρ v) =
      (Bool.or (eval boolAlg (fun v => (ρ v).1) u) (eval boolAlg (fun v => (ρ v).1) v),
       Bool.or (eval boolAlg (fun v => (ρ v).2.1) u) (eval boolAlg (fun v => (ρ v).2.1) v),
       Bool.or (eval boolAlg (fun v => (ρ v).2.2) u) (eval boolAlg (fun v => (ρ v).2.2) v))
    rw [eval_stdB3_coords u ρ, eval_stdB3_coords v ρ]
    rfl

private theorem must_have_otherVar (t : OrNotTerm) (h : isSingleBooleanAxiom t) :
    hasOtherVar 0 t := by
  by_cases ho : hasOtherVar 0 t
  · exact ho
  · exfalso
    have hsat : satisfies badB3Alg t := by
      intro ρ
      rw [(eval_badB3_of_only_var0 t ho ρ).1, eval_stdB3_coords t ρ]
      rw [h.1 (fun v => (ρ v).1), h.1 (fun v => (ρ v).2.1), h.1 (fun v => (ρ v).2.2)]
      rfl
    have hcomm := (h.2 badB3Alg hsat).2 x0B3 y0B3
    simp [badB3Alg, x0B3, y0B3, b3Or] at hcomm

private theorem symLen_pos : ∀ t : OrNotTerm, 1 ≤ symLen t
  | .var _ => Nat.le_refl 1
  | .neg u => by have := symLen_pos u; simp only [symLen]; omega
  | .or u v => by have := symLen_pos u; have := symLen_pos v; simp only [symLen]; omega

private theorem symLen_ge2_of_neg : ∀ t : OrNotTerm, hasNeg t → 2 ≤ symLen t
  | .var _, h => False.elim h
  | .neg u, _ => by have := symLen_pos u; simp only [symLen]; omega
  | .or u v, _ => by have := symLen_pos u; have := symLen_pos v; simp only [symLen]; omega

private theorem symLen_ge3_of_or : ∀ t : OrNotTerm, hasOr t → 3 ≤ symLen t
  | .var _, h => False.elim h
  | .neg u, h => by have := symLen_ge3_of_or u h; simp only [symLen]; omega
  | .or u v, _ => by have := symLen_pos u; have := symLen_pos v; simp only [symLen]; omega

private theorem symLen_ge4_of_neg_or :
    ∀ t : OrNotTerm, hasNeg t → hasOr t → 4 ≤ symLen t
  | .var _, hn, _ => False.elim hn
  | .neg u, _, ho => by
    have h3 := symLen_ge3_of_or u ho
    simp only [symLen]
    omega
  | .or u v, hn, _ => by
    simp only [symLen]
    rcases hn with hu | hv
    · have h2 := symLen_ge2_of_neg u hu
      have h1 := symLen_pos v
      omega
    · have h1 := symLen_pos u
      have h2 := symLen_ge2_of_neg v hv
      omega

theorem OMA.solution : type_of% @OMA.S_boolean_identity_or_not_19.main := by
  intro t h
  have hv0 := must_have_var0 t h
  have hvo := must_have_otherVar t h
  have hng := must_have_neg t h
  have hor := must_have_or t h
  have hlen : eqLen t ≥ 6 := by
    unfold eqLen
    have h4 := symLen_ge4_of_neg_or t hng hor
    omega
  exact ⟨hv0, hvo, hng, hor, hlen⟩

