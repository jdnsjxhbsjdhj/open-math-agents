import OMAStatements.S_mo_393168
import Mathlib

open OMA.S_mo_393168

theorem OMA.solution : type_of% @OMA.S_mo_393168.main := by
  intro n
  dsimp only
  let Sn := {x : Fin (n + 1) → ℝ // ∑ i : Fin (n + 1), (x i) ^ 2 = 1}
  let I := {t : ℝ // 0 ≤ t ∧ t ≤ 1}
  let rel : (Sn × I) → (Sn × I) → Prop := fun p q =>
    p = q ∨ (p.2.1 = 1 ∧ q.2.1 = 1 ∧ ∀ i : Fin (n + 1), p.1.1 i = -q.1.1 i)
  let antip : Sn → Sn := fun x => ⟨fun i => -x.1 i, by have := x.2; simpa using this⟩
  let rpRel : Sn → Sn → Prop := fun x y => x = y ∨ x = antip y
  have hE : Equivalence rel := {
    refl := fun p => Or.inl rfl
    symm := by
      rintro p q (rfl | ⟨hp, hq, hn⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hp, fun i => by linarith [hn i]⟩
    trans := by
      rintro p q r (rfl | ⟨hp, hq, hn1⟩) (rfl | ⟨hq', hr, hn2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hq', hr, hn2⟩
      · exact Or.inr ⟨hp, hq, hn1⟩
      · exact Or.inl (Prod.ext (Subtype.ext (funext fun i => by linarith [hn1 i, hn2 i]))
          (Subtype.ext (hp.trans hr.symm)))
  }
  have hRP : Equivalence rpRel := {
    refl := fun x => Or.inl rfl
    symm := by
      rintro x y (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (Subtype.ext (funext fun i => by
          have hi := congr_fun (congr_arg Subtype.val h) i
          dsimp only [antip] at hi ⊢; linarith))
    trans := by
      rintro x y z (rfl | h1) (rfl | h2)
      · exact Or.inl rfl
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inl (Subtype.ext (funext fun i => by
          have hi1 := congr_fun (congr_arg Subtype.val h1) i
          have hi2 := congr_fun (congr_arg Subtype.val h2) i
          dsimp only [antip] at hi1 hi2; linarith))
  }
  refine ⟨⟨hE, hRP, ?_, ?_, fun _ => rfl, ?_, ?_⟩, ?_⟩
  · -- (2a) Boundary bijection S^n -> rho^-1(0)
    constructor
    · intro x y hxy
      have hq : Quotient.mk ⟨rel, hE⟩ (x, (⟨0, le_rfl, zero_le_one⟩ : I)) =
          Quotient.mk ⟨rel, hE⟩ (y, (⟨0, le_rfl, zero_le_one⟩ : I)) := congr_arg Subtype.val hxy
      rcases Quotient.exact hq with heq | ⟨h1, _, _⟩
      · exact congr_arg Prod.fst heq
      · norm_num at h1
    · rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (fun p hp => ?_) hq
      change p.2.1 = 0 at hp
      exact ⟨p.1, Subtype.ext (Quotient.sound (Or.inl (Prod.ext rfl (Subtype.ext hp.symm))))⟩
  · -- (2b) Core bijection RP^n -> rho^-1(1)
    constructor
    · intro c₁ c₂ heq
      refine Quotient.inductionOn₂ c₁ c₂ (fun x y h => ?_) heq
      have hq : Quotient.mk ⟨rel, hE⟩ (x, (⟨1, zero_le_one, le_rfl⟩ : I)) =
          Quotient.mk ⟨rel, hE⟩ (y, (⟨1, zero_le_one, le_rfl⟩ : I)) := congr_arg Subtype.val h
      rcases Quotient.exact hq with hxy | ⟨_, _, hn⟩
      · exact Quotient.sound (Or.inl (congr_arg Prod.fst hxy))
      · exact Quotient.sound (Or.inr (Subtype.ext (funext hn)))
    · rintro ⟨q, hq⟩
      refine Quotient.inductionOn q (fun p hp => ?_) hq
      change p.2.1 = 1 at hp
      exact ⟨Quotient.mk ⟨rpRel, hRP⟩ p.1, Subtype.ext (Quotient.sound (Or.inl (Prod.ext rfl (Subtype.ext hp.symm))))⟩
  · -- (3a) Odd map extension
    intro f hodd
    let F : Quotient (⟨rel, hE⟩ : Setoid (Sn × I)) → Quotient (⟨rel, hE⟩ : Setoid (Sn × I)) :=
      Quotient.map (fun p => (f p.1, p.2)) (by
        rintro p q (rfl | ⟨hp, hq, hn⟩)
        · exact Or.inl rfl
        · have heq : p.1 = antip q.1 := Subtype.ext (funext hn)
          refine Or.inr ⟨hp, hq, fun i => ?_⟩
          have hfq : f (antip q.1) = antip (f q.1) := hodd q.1
          rw [← heq] at hfq
          exact congr_fun (congr_arg Subtype.val hfq) i)
    exact ⟨F, fun _ _ => rfl, fun q => Quotient.inductionOn q fun _ => rfl⟩
  · -- (3b) Antipodal involution extends and fixes core RP^n
    let A : Quotient (⟨rel, hE⟩ : Setoid (Sn × I)) → Quotient (⟨rel, hE⟩ : Setoid (Sn × I)) :=
      Quotient.map (fun p => (antip p.1, p.2)) (by
        rintro p q (rfl | ⟨hp, hq, hn⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hp, hq, fun i => by dsimp only [antip]; linarith [hn i]⟩)
    refine ⟨A, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro q
      refine Quotient.inductionOn q fun p => ?_
      exact Quotient.sound (Or.inl (Prod.ext (Subtype.ext (funext fun i => neg_neg (p.1.1 i))) rfl))
    · intro q hq
      refine Quotient.inductionOn q (fun p hp => ?_) hq
      change p.2.1 = 1 at hp
      exact Quotient.sound (Or.inr ⟨hp, hp, fun _ => rfl⟩)
    · intro q
      refine Quotient.inductionOn q fun p => ?_
      exact Quotient.sound (Or.inr rfl)
  · -- (4) Euler characteristic and det(-I_3), det(-I_4)
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [Matrix.det_neg, Matrix.det_one]; norm_num
    · rw [Matrix.det_neg, Matrix.det_one]; norm_num
