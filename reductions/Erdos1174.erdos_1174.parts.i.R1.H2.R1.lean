import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1

namespace OMA.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1

/- Each label has two formal ends. An ordered triple (i,j,k) prescribes
the sides AB, BC, AC of a triangle. Glue only the ends forced together
by these prescriptions. -/
/-- Local path calculation. Concatenate the paths at the center of a
three-edge star and transport the three remaining sides to its tips. -/
def H1 : Prop :=
  ∀ (I : Type) (glue : I × Bool → I × Bool → Prop),
  let linked := Relation.EqvGen glue
  let side := fun p q : I × Bool =>
    ∃ (i : I) (b : Bool), linked p (i,b) ∧ linked q (i,!b)
  let obstruction : Prop :=
    ∃ (i j k : I) (a b c : Bool),
      linked (i,a) (j,b) ∧ linked (i,a) (k,c) ∧
      side (i,!a) (j,!b) ∧ side (i,!a) (k,!c) ∧ side (j,!b) (k,!c)
  ∀ p q r s : I × Bool,
    side p q → side p r → side p s →
    side q r → side q s → side r s → obstruction

/-- Find an ordered triple system of uncountable chromatic number
avoiding two finite path configurations in its end identifications.
Only prescribed triples need to be tested for monochromaticity. -/
def H2 : Prop :=
  ∃ (I : Type) (T : I → I → I → Prop),
  let glue := fun p q : I × Bool =>
    ∃ i j k : I, T i j k ∧
      ((p = (i, false) ∧ q = (k, false)) ∨
       (p = (i, true) ∧ q = (j, false)) ∨
       (p = (j, true) ∧ q = (k, true)))
  let linked := Relation.EqvGen glue
  let side := fun p q : I × Bool =>
    ∃ (i : I) (b : Bool), linked p (i,b) ∧ linked q (i,!b)
  let obstruction : Prop :=
    ∃ (i j k : I) (a b c : Bool),
      linked (i,a) (j,b) ∧ linked (i,a) (k,c) ∧
      side (i,!a) (j,!b) ∧ side (i,!a) (k,!c) ∧ side (j,!b) (k,!c)
  (∀ i : I, ¬ linked (i,false) (i,true)) ∧ ¬ obstruction ∧
    ∀ f : I → ℕ, ∃ i j k : I, T i j k ∧ f i = f j ∧ f j = f k

theorem main : H1 → H2 → OMA.R_Erdos1174_erdos_1174_parts_i_R1.H2 := by
  intro extract system
  obtain ⟨I,T,hs⟩ := system
  let glue := fun p q : I × Bool =>
    ∃ i j k : I, T i j k ∧
      ((p = (i, false) ∧ q = (k, false)) ∨
       (p = (i, true) ∧ q = (j, false)) ∨
       (p = (j, true) ∧ q = (k, true)))
  let linked := Relation.EqvGen glue
  let side := fun p q : I × Bool =>
    ∃ (i : I) (b : Bool), linked p (i,b) ∧ linked q (i,!b)
  obtain ⟨sep,avoid,ramsey⟩ := hs
  let V := Quot glue
  let v : I × Bool → V := Quot.mk glue
  have complete : ∀ p q : I × Bool, v p = v q → linked p q := by
    intro p q h
    exact Quot.eqvGen_exact h
  let E : V → V → Prop := fun x y =>
    ∃ (i : I) (b : Bool), x = v (i,b) ∧ y = v (i,!b)
  have liftSide : ∀ p q : I × Bool, E (v p) (v q) → side p q := by
    rintro p q ⟨i,b,h,g⟩
    exact ⟨i,b,complete _ _ h,complete _ _ g⟩
  refine ⟨V,E,?_,?_,?_,?_⟩
  · rintro x y ⟨i,b,rfl,rfl⟩
    exact ⟨i,!b,rfl,by simp⟩
  · rintro x ⟨i,b,rfl,h⟩
    cases b
    · exact sep i (complete _ _ h)
    · exact sep i (complete _ _ h.symm)
  · intro x y z w
    induction x using Quot.inductionOn with | _ p =>
      induction y using Quot.inductionOn with | _ q =>
        induction z using Quot.inductionOn with | _ r =>
          induction w using Quot.inductionOn with | _ s =>
            intro a b c d e f
            exact avoid (extract I glue p q r s (liftSide _ _ a) (liftSide _ _ b)
              (liftSide _ _ c) (liftSide _ _ d) (liftSide _ _ e) (liftSide _ _ f))
  · intro c _
    obtain ⟨i,j,k,t,h,g⟩ := ramsey (fun i => c (v (i,false)) (v (i,true)))
    have A : v (i,false) = v (k,false) := Quot.sound ⟨i,j,k,t,Or.inl ⟨rfl,rfl⟩⟩
    have B : v (i,true) = v (j,false) := Quot.sound ⟨i,j,k,t,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    have C : v (j,true) = v (k,true) := Quot.sound ⟨i,j,k,t,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    refine ⟨v (i,false),v (i,true),v (j,true),⟨i,false,rfl,rfl⟩,
      ⟨j,false,B,rfl⟩,⟨k,false,A,C⟩,?_,?_⟩
    · exact h.trans (congrArg (fun x => c x (v (j,true))) B.symm)
    · rw [B,A]
      exact g.trans (congrArg (c (v (k,false))) C.symm)

end OMA.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1
