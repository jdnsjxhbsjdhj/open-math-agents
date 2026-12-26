import OMAStatements.S_mo_497534

open OMA.S_mo_497534
open CategoryTheory

theorem pathEnd_eq {n : ℕ} (S : Finset (Fin n)) (l : List (Fin n)) :
    pathEnd S l = l.toFinset ∪ S := by
  induction l generalizing S with
  | nil => simp [pathEnd]
  | cons i l ih =>
    simp only [pathEnd, ih, List.toFinset_cons]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

theorem pathComp_transport {C : Type} [Category.{0} C] {n : ℕ} (X : Finset (Fin n) → C)
    (f : ∀ (S : Finset (Fin n)) (i : Fin n), X S ⟶ X (insert i S))
    (A B : Finset (Fin n)) (hAB : A = B) (l : List (Fin n)) (h : pathEnd A l = pathEnd B l) :
    pathComp X f A l ≫ eqToHom (congrArg X h) =
      eqToHom (congrArg X hAB) ≫ pathComp X f B l := by
  subst hAB
  simp

theorem swap_step {C : Type} [Category.{0} C] {n : ℕ} (X : Finset (Fin n) → C)
    (f : ∀ (S : Finset (Fin n)) (i : Fin n), X S ⟶ X (insert i S))
    {T P Q : C} (A B : Finset (Fin n)) (hAB : A = B) (l : List (Fin n))
    (h : pathEnd A l = pathEnd B l) (u₁ : T ⟶ P) (u₂ : P ⟶ X A) (v₁ : T ⟶ Q) (v₂ : Q ⟶ X B)
    (huv : u₁ ≫ u₂ ≫ eqToHom (congrArg X hAB) = v₁ ≫ v₂) :
    (u₁ ≫ u₂ ≫ pathComp X f A l) ≫ eqToHom (congrArg X h) = v₁ ≫ v₂ ≫ pathComp X f B l := by
  subst hAB
  simp only [eqToHom_refl, Category.comp_id] at huv ⊢
  rw [← Category.assoc, huv, Category.assoc]

theorem cons_step {C : Type} [Category.{0} C] {n : ℕ} (X : Finset (Fin n) → C)
    (f : ∀ (S : Finset (Fin n)) (i : Fin n), X S ⟶ X (insert i S))
    {T : C} (A : Finset (Fin n)) (l₁ l₂ : List (Fin n)) (h : pathEnd A l₁ = pathEnd A l₂)
    (u : T ⟶ X A) (hyp : pathComp X f A l₁ ≫ eqToHom (congrArg X h) = pathComp X f A l₂) :
    (u ≫ pathComp X f A l₁) ≫ eqToHom (congrArg X h) = u ≫ pathComp X f A l₂ := by
  rw [Category.assoc, hyp]

theorem OMA.solution : type_of% @OMA.S_mo_497534.main := by
  intro C _ n X f
  constructor
  · intro hface S l₁ l₂ h hp
    induction hp generalizing S with
    | nil => intro _ _; simp
    | cons x p ih =>
      intro hnd hdis
      have hnd' := (List.nodup_cons.mp hnd)
      refine cons_step X f (insert x S) _ _ h (f S x) (ih (insert x S) h hnd'.2 ?_)
      intro i hi hiS
      rcases Finset.mem_insert.mp hiS with rfl | hiS'
      · exact hnd'.1 hi
      · exact hdis i (List.mem_cons_of_mem _ hi) hiS'
    | swap x y l =>
      intro hnd hdis
      have hyx : y ≠ x := by
        have := (List.nodup_cons.mp hnd).1
        intro e; exact this (e ▸ List.mem_cons_self)
      have hy : y ∉ S := hdis y List.mem_cons_self
      have hx : x ∉ S := hdis x (List.mem_cons_of_mem _ List.mem_cons_self)
      exact swap_step X f _ _ (Finset.insert_comm x y S) l h (f S y) (f (insert y S) x)
        (f S x) (f (insert x S) y) (hface S y x hy hx hyx)
    | trans p₁ p₂ ih₁ ih₂ =>
      intro hnd hdis
      rename_i la lb lc
      have h12 : pathEnd S la = pathEnd S lb := by
        rw [pathEnd_eq, pathEnd_eq, List.toFinset_eq_of_perm _ _ p₁]
      have h23 : pathEnd S lb = pathEnd S lc := h12.symm.trans h
      have hnd2 : lb.Nodup := p₁.nodup_iff.mp hnd
      have hdis2 : ∀ i ∈ lb, i ∉ S := fun i hi => hdis i (p₁.mem_iff.mpr hi)
      rw [← ih₂ S h23 hnd2 hdis2, ← ih₁ S h12 hnd hdis, Category.assoc, eqToHom_trans]
  · intro hpath S i j hi hj hij
    have hnd : [i, j].Nodup := by simp [hij]
    have hdis : ∀ k ∈ [i, j], k ∉ S := by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    have := hpath S [i, j] [j, i] (Finset.insert_comm j i S) (List.Perm.swap j i []) hnd hdis
    simpa [pathComp, pathEnd] using this
