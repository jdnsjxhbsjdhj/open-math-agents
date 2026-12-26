import OMAStatements.S_mo_164087
import Mathlib

namespace OMA_Helpers

open CategoryTheory CategoryTheory.Limits OMA.S_mo_164087

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A]

theorem key {P M : A} (a : P ⟶ M) (b : M ⟶ P) (r : M ⟶ P) (s : P ⟶ M)
    (c : P ⟶ M) (d : M ⟶ P) (hr : a ≫ r = 𝟙 P) (hs : s ≫ b = 𝟙 P)
    (hsp : 𝟙 M = r ≫ c + d ≫ s) :
    𝟙 M - b ≫ s - r ≫ a + r ≫ a ≫ b ≫ s = 0 := by
  have h1 : (𝟙 M - r ≫ a) ≫ r = 0 := by simp [Preadditive.sub_comp, hr]
  have h2 : s ≫ (𝟙 M - b ≫ s) = 0 := by
    simp [Preadditive.comp_sub, reassoc_of% hs]
  have h3 : (𝟙 M - r ≫ a) ≫ 𝟙 M ≫ (𝟙 M - b ≫ s) = 0 := by
    rw [hsp, Preadditive.add_comp, Preadditive.comp_add, ← hsp]
    simp only [Category.assoc]
    rw [h2, reassoc_of% h1]
    simp
  rw [← h3]
  simp only [Category.id_comp, Preadditive.sub_comp, Preadditive.comp_sub, Category.comp_id,
    Category.assoc]
  abel

theorem sq {W B C D : A} {x : W ⟶ B} {y y' : B ⟶ D} {z z' : W ⟶ C} {t : C ⟶ D}
    (h1 : y = y') (h2 : z = z') (h : x ≫ y' = z' ≫ t) : x ≫ y = z ≫ t := by
  rw [h1, h2, h]

theorem comm0 (C : ChainComplex A ℕ) (h : ∀ n m, C.X n ⟶ C.X m) (p : C ⟶ C)
    (D : C.X 1 ⟶ C.X 0) (hD : C.d 1 0 = D) (H : p.f 0 = 0 + h 0 1 ≫ D + 𝟙 _) :
    p.f 0 = dNext 0 h + prevD 0 h + (𝟙 C : C ⟶ C).f 0 := by
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, hD, H]
  simp

theorem commS (C : ChainComplex A ℕ) (h : ∀ n m, C.X n ⟶ C.X m) (p : C ⟶ C) (n : ℕ)
    (D : C.X (n+1) ⟶ C.X n) (hD : C.d (n+1) n = D)
    (D' : C.X (n+2) ⟶ C.X (n+1)) (hD' : C.d (n+2) (n+1) = D')
    (H : p.f (n+1) = D ≫ h n (n+1) + h (n+1) (n+2) ≫ D' + 𝟙 _) :
    p.f (n+1) = dNext (n+1) h + prevD (n+1) h + (𝟙 C : C ⟶ C).f (n+1) := by
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, hD, hD', H]
  simp

variable [HasZeroObject A] [HasBinaryBiproducts A]
variable {P M X : A}

open ZeroObject

theorem mid (a : P ⟶ M) (e : P ⟶ X) (b : M ⟶ P) (i : X ⟶ P) (r : M ⟶ P) (s : P ⟶ M)
    (hk : 𝟙 M - b ≫ s - r ≫ a + r ≫ e ≫ i ≫ s = 0) :
    biprod.desc (r ≫ e) (𝟙 X) ≫ biprod.lift (-(i ≫ s)) (𝟙 X) =
      biprod.desc b i ≫ biprod.lift (-s) 0 + biprod.desc r 0 ≫ biprod.lift (-a) e +
        𝟙 (M ⊞ X) := by
  ext
  · simp
    rw [← sub_eq_zero, ← neg_eq_zero, ← hk]
    abel
  · simp
  · simp
  · simp

noncomputable def fT (e : P ⟶ X) (r : M ⟶ P) : ∀ n, totalObj P M X n ⟶ pointObj X n
  | 0 => 0
  | 1 => biprod.desc (r ≫ e) (𝟙 X)
  | _ + 2 => 0

noncomputable def gT (i : X ⟶ P) (s : P ⟶ M) : ∀ n, pointObj X n ⟶ totalObj P M X n
  | 0 => 0
  | 1 => biprod.lift (-(i ≫ s)) (𝟙 X)
  | _ + 2 => 0

noncomputable def hT (r : M ⟶ P) (s : P ⟶ M) : ∀ n m, totalObj P M X n ⟶ totalObj P M X m
  | 0, 1 => biprod.lift (-s) 0
  | 1, 2 => biprod.desc r 0
  | _, _ => 0

theorem equiv (a : P ⟶ M) (e : P ⟶ X) (b : M ⟶ P) (i : X ⟶ P)
    (w : a ≫ b = e ≫ i) (r : M ⟶ P) (s : P ⟶ M)
    (c : P ⟶ M) (d : M ⟶ P) (hr : a ≫ r = 𝟙 P) (hs : s ≫ b = 𝟙 P) (hsr : s ≫ r = 0)
    (hsp : 𝟙 M = r ≫ c + d ≫ s) :
    Nonempty (HomotopyEquiv (total a e b i w) (point X)) := by
  have hk := key a b r s c d hr hs hsp
  rw [reassoc_of% w] at hk
  have d1 : ∀ n, (total a e b i w).d (n+1) n = totalD a e b i n := fun n =>
    ChainComplex.of_d _ _ _
  have d2 : ∀ n, (point X).d (n+1) n = (0 : pointObj X (n+1) ⟶ pointObj X n) := fun n =>
    ChainComplex.of_d (pointObj X) (fun _ => 0) n
  let f : total a e b i w ⟶ point X :=
    { f := fT e r
      comm' := by
        rintro _ n rfl
        refine sq (d2 n) (d1 n) ?_
        rcases n with _ | _ | n
        · exact comp_zero.trans comp_zero.symm
        · have h : (0 : P ⟶ 0) ≫ (0 : 0 ⟶ X) =
              biprod.lift (-a) e ≫ biprod.desc (r ≫ e) (𝟙 X) := by
            simp [biprod.lift_desc, reassoc_of% hr]
          exact h
        · exact comp_zero.trans comp_zero.symm }
  let g : point X ⟶ total a e b i w :=
    { f := gT i s
      comm' := by
        rintro _ n rfl
        refine sq (d1 n) (d2 n) ?_
        rcases n with _ | _ | n
        · have h : biprod.lift (-(i ≫ s)) (𝟙 X) ≫ biprod.desc b i =
              (0 : X ⟶ 0) ≫ (0 : 0 ⟶ P) := by
            simp [biprod.lift_desc, hs]
          exact h
        · exact zero_comp.trans zero_comp.symm
        · exact zero_comp.trans zero_comp.symm }
  refine ⟨⟨f, g, ⟨hT r s, ?_, ?_⟩, Homotopy.ofEq ?_⟩⟩
  · intro n m h
    rcases n with _ | _ | n <;> rcases m with _ | _ | _ | m <;> first | rfl | exact absurd rfl h
  · intro n
    rcases n with _ | _ | _ | n
    · refine comm0 _ _ _ _ (d1 0) ?_
      have h : (0 : P ⟶ 0) ≫ (0 : 0 ⟶ P) =
          0 + biprod.lift (-s) 0 ≫ biprod.desc b i + 𝟙 P := by
        simp [biprod.lift_desc, hs]
      exact h
    · exact commS _ _ _ 0 _ (d1 0) _ (d1 1) (mid a e b i r s hk)
    · refine commS _ _ _ 1 _ (d1 1) _ (d1 2) ?_
      have h : (0 : P ⟶ 0) ≫ (0 : 0 ⟶ P) =
          biprod.lift (-a) e ≫ biprod.desc r 0 + (0 : P ⟶ 0) ≫ (0 : 0 ⟶ P) + 𝟙 P := by
        simp [biprod.lift_desc, hr]
      exact h
    · exact (isZero_zero A).eq_of_src _ _
  · ext n
    rcases n with _ | _ | n
    · exact (isZero_zero A).eq_of_src _ _
    · have h : biprod.lift (-(i ≫ s)) (𝟙 X) ≫ biprod.desc (r ≫ e) (𝟙 X) = 𝟙 X := by
        simp [biprod.lift_desc, reassoc_of% hsr]
      exact h
    · exact (isZero_zero A).eq_of_src _ _

end OMA_Helpers

open CategoryTheory CategoryTheory.Limits OMA.S_mo_164087 in
theorem OMA.solution : type_of% @OMA.S_mo_164087.main := by
  intro A B _ _ _ _ _ _ R X
  have := R.additive_F
  have hsr : R.F.map (R.right.unit.app (R.E.obj X)) ≫ R.F.map (R.left.counit.app (R.E.obj X)) = 0 := by
    rw [← R.F.map_comp, ← NatTrans.comp_app, R.bubble]
    simp
  have hsp : 𝟙 (R.F.obj (R.E.obj (R.F.obj (R.E.obj X)))) =
      R.F.map (R.left.counit.app (R.E.obj X)) ≫ R.F.map (R.cup.app (R.E.obj X)) +
      R.F.map (R.cap.app (R.E.obj X)) ≫ R.F.map (R.right.unit.app (R.E.obj X)) := by
    have h := congrArg (fun t => R.F.map (NatTrans.app t (R.E.obj X))) R.split
    simpa using h
  constructor
  · refine OMA_Helpers.equiv _ _ _ _ _ (R.F.map (R.left.counit.app (R.E.obj X)))
      (R.F.map (R.right.unit.app (R.E.obj X))) _ _ ?_ ?_ hsr hsp
    · rw [← R.F.map_comp, R.left.left_triangle_components, R.F.map_id]
    · exact R.right.left_triangle_components _
  · refine OMA_Helpers.equiv _ _ _ _ _ (R.F.map (R.left.counit.app (R.E.obj X)))
      (R.F.map (R.right.unit.app (R.E.obj X))) _ _ ?_ ?_ hsr hsp
    · exact R.left.right_triangle_components _
    · rw [← R.F.map_comp, R.right.right_triangle_components, R.F.map_id]
