import OMAStatements.S_mo_413669

namespace OMA.P_mo_413669

open OMA.S_mo_413669

private theorem int_weak {Γ Δ : List Formula} {φ : Formula}
    (h : IntND Γ φ) (hsub : ∀ x, x ∈ Γ → x ∈ Δ) : IntND Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact .ax (hsub _ hm)
  | botE _ ih => exact .botE (ih hsub)
  | impI _ ih =>
    exact .impI (ih fun x hx => by
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.mem_cons_of_mem _ (hsub x ht))
  | impE _ _ ih1 ih2 => exact .impE (ih1 hsub) (ih2 hsub)
  | conjI _ _ ih1 ih2 => exact .conjI (ih1 hsub) (ih2 hsub)
  | conjE₁ _ ih => exact .conjE₁ (ih hsub)
  | conjE₂ _ ih => exact .conjE₂ (ih hsub)
  | disjI₁ _ ih => exact .disjI₁ (ih hsub)
  | disjI₂ _ ih => exact .disjI₂ (ih hsub)
  | disjE _ _ _ ih0 ih1 ih2 =>
    exact .disjE (ih0 hsub)
      (ih1 fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (hsub x ht))
      (ih2 fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (hsub x ht))

private theorem class_weak {Γ Δ : List Formula} {φ : Formula}
    (h : ClassND Γ φ) (hsub : ∀ x, x ∈ Γ → x ∈ Δ) : ClassND Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact .ax (hsub _ hm)
  | botE _ ih => exact .botE (ih hsub)
  | dne _ ih => exact .dne (ih hsub)
  | impI _ ih =>
    exact .impI (ih fun x hx => by
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.mem_cons_of_mem _ (hsub x ht))
  | impE _ _ ih1 ih2 => exact .impE (ih1 hsub) (ih2 hsub)
  | conjI _ _ ih1 ih2 => exact .conjI (ih1 hsub) (ih2 hsub)
  | conjE₁ _ ih => exact .conjE₁ (ih hsub)
  | conjE₂ _ ih => exact .conjE₂ (ih hsub)
  | disjI₁ _ ih => exact .disjI₁ (ih hsub)
  | disjI₂ _ ih => exact .disjI₂ (ih hsub)
  | disjE _ _ _ ih0 ih1 ih2 =>
    exact .disjE (ih0 hsub)
      (ih1 fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (hsub x ht))
      (ih2 fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (hsub x ht))

private theorem int_dne_neg {Γ : List Formula} {φ : Formula}
    (h : IntND Γ (neg (neg (neg φ)))) : IntND Γ (neg φ) := by
  apply IntND.impI
  apply IntND.impE (int_weak h fun _ hx => List.mem_cons_of_mem _ hx)
  apply IntND.impI
  exact IntND.impE (IntND.ax List.mem_cons_self) (IntND.ax (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem int_gg_dne {Γ : List Formula} : ∀ φ : Formula, IntND Γ (neg (neg (gg φ))) → IntND Γ (gg φ)
  | .var _, h => int_dne_neg h
  | .bot, h =>
    IntND.impE h (IntND.impI (IntND.ax List.mem_cons_self))
  | .imp φ ψ, h => by
    apply IntND.impI
    apply int_gg_dne ψ
    apply IntND.impI
    have hnn : IntND (neg (gg ψ) :: gg φ :: Γ) (neg (neg (.imp (gg φ) (gg ψ)))) :=
      int_weak h (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    apply IntND.impE hnn
    apply IntND.impI
    have hf : IntND (.imp (gg φ) (gg ψ) :: neg (gg ψ) :: gg φ :: Γ) (.imp (gg φ) (gg ψ)) :=
      IntND.ax List.mem_cons_self
    have ha : IntND (.imp (gg φ) (gg ψ) :: neg (gg ψ) :: gg φ :: Γ) (gg φ) :=
      IntND.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnb : IntND (.imp (gg φ) (gg ψ) :: neg (gg ψ) :: gg φ :: Γ) (neg (gg ψ)) :=
      IntND.ax (List.mem_cons_of_mem _ List.mem_cons_self)
    exact IntND.impE hnb (IntND.impE hf ha)
  | .conj φ ψ, h => by
    apply IntND.conjI
    · apply int_gg_dne φ
      apply IntND.impI
      have hnn : IntND (neg (gg φ) :: Γ) (neg (neg (gg (.conj φ ψ)))) :=
        int_weak h (fun _ hx => List.mem_cons_of_mem _ hx)
      apply IntND.impE hnn
      apply IntND.impI
      exact IntND.impE (IntND.ax (List.mem_cons_of_mem _ List.mem_cons_self))
        (IntND.conjE₁ (IntND.ax List.mem_cons_self))
    · apply int_gg_dne ψ
      apply IntND.impI
      have hnn : IntND (neg (gg ψ) :: Γ) (neg (neg (gg (.conj φ ψ)))) :=
        int_weak h (fun _ hx => List.mem_cons_of_mem _ hx)
      apply IntND.impE hnn
      apply IntND.impI
      exact IntND.impE (IntND.ax (List.mem_cons_of_mem _ List.mem_cons_self))
        (IntND.conjE₂ (IntND.ax List.mem_cons_self))
  | .disj _ _, h => int_dne_neg h

private theorem int_to_class {Γ : List Formula} {φ : Formula} (h : IntND Γ φ) : ClassND Γ φ := by
  induction h with
  | ax hm => exact .ax hm
  | botE _ ih => exact .botE ih
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | conjI _ _ ih1 ih2 => exact .conjI ih1 ih2
  | conjE₁ _ ih => exact .conjE₁ ih
  | conjE₂ _ ih => exact .conjE₂ ih
  | disjI₁ _ ih => exact .disjI₁ ih
  | disjI₂ _ ih => exact .disjI₂ ih
  | disjE _ _ _ ih0 ih1 ih2 => exact .disjE ih0 ih1 ih2

private theorem class_to_int {Γ : List Formula} {φ : Formula} (h : ClassND Γ φ) :
    IntND (Γ.map gg) (gg φ) := by
  induction h with
  | ax hm => exact .ax (List.mem_map_of_mem hm)
  | botE _ ih => exact .botE ih
  | dne _ ih => exact int_gg_dne _ ih
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | conjI _ _ ih1 ih2 => exact .conjI ih1 ih2
  | conjE₁ _ ih => exact .conjE₁ ih
  | conjE₂ _ ih => exact .conjE₂ ih
  | disjI₁ _ ih =>
    apply IntND.impI
    exact IntND.impE (IntND.conjE₁ (IntND.ax List.mem_cons_self))
      (int_weak ih fun _ hx => List.mem_cons_of_mem _ hx)
  | disjI₂ _ ih =>
    apply IntND.impI
    exact IntND.impE (IntND.conjE₂ (IntND.ax List.mem_cons_self))
      (int_weak ih fun _ hx => List.mem_cons_of_mem _ hx)
  | @disjE Γ' φ' ψ' χ' h0 h1 h2 ih0 ih1 ih2 =>
    apply int_gg_dne χ'
    apply IntND.impI
    have h0' : IntND (neg (gg χ') :: Γ'.map gg) (gg (.disj φ' ψ')) :=
      int_weak ih0 (fun _ hx => List.mem_cons_of_mem _ hx)
    apply IntND.impE h0'
    apply IntND.conjI
    · apply IntND.impI
      have h1' : IntND (gg φ' :: neg (gg χ') :: Γ'.map gg) (gg χ') :=
        int_weak ih1 (fun x hx => by
          cases hx with
          | head => exact List.mem_cons_self
          | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      exact IntND.impE (IntND.ax (List.mem_cons_of_mem _ List.mem_cons_self)) h1'
    · apply IntND.impI
      have h2' : IntND (gg ψ' :: neg (gg χ') :: Γ'.map gg) (gg χ') :=
        int_weak ih2 (fun x hx => by
          cases hx with
          | head => exact List.mem_cons_self
          | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      exact IntND.impE (IntND.ax (List.mem_cons_of_mem _ List.mem_cons_self)) h2'

private theorem class_equiv : ∀ φ : Formula, ClassND [] (.imp (gg φ) φ) ∧ ClassND [] (.imp φ (gg φ))
  | .var n => by
    constructor
    · apply ClassND.impI
      exact ClassND.dne (ClassND.ax List.mem_cons_self)
    · apply ClassND.impI
      apply ClassND.impI
      exact ClassND.impE (ClassND.ax List.mem_cons_self) (ClassND.ax (List.mem_cons_of_mem _ List.mem_cons_self))
  | .bot => ⟨.impI (.ax List.mem_cons_self), .impI (.ax List.mem_cons_self)⟩
  | .imp φ ψ => by
    obtain ⟨hφ1, hφ2⟩ := class_equiv φ
    obtain ⟨hψ1, hψ2⟩ := class_equiv ψ
    constructor
    · apply ClassND.impI
      apply ClassND.impI
      exact ClassND.impE (class_weak hψ1 (fun _ hx => nomatch hx))
        (ClassND.impE (ClassND.ax (List.mem_cons_of_mem _ List.mem_cons_self))
          (ClassND.impE (class_weak hφ2 (fun _ hx => nomatch hx)) (ClassND.ax List.mem_cons_self)))
    · apply ClassND.impI
      apply ClassND.impI
      exact ClassND.impE (class_weak hψ2 (fun _ hx => nomatch hx))
        (ClassND.impE (ClassND.ax (List.mem_cons_of_mem _ List.mem_cons_self))
          (ClassND.impE (class_weak hφ1 (fun _ hx => nomatch hx)) (ClassND.ax List.mem_cons_self)))
  | .conj φ ψ => by
    obtain ⟨hφ1, hφ2⟩ := class_equiv φ
    obtain ⟨hψ1, hψ2⟩ := class_equiv ψ
    constructor
    · apply ClassND.impI
      exact ClassND.conjI
        (ClassND.impE (class_weak hφ1 (fun _ hx => nomatch hx)) (ClassND.conjE₁ (ClassND.ax List.mem_cons_self)))
        (ClassND.impE (class_weak hψ1 (fun _ hx => nomatch hx)) (ClassND.conjE₂ (ClassND.ax List.mem_cons_self)))
    · apply ClassND.impI
      exact ClassND.conjI
        (ClassND.impE (class_weak hφ2 (fun _ hx => nomatch hx)) (ClassND.conjE₁ (ClassND.ax List.mem_cons_self)))
        (ClassND.impE (class_weak hψ2 (fun _ hx => nomatch hx)) (ClassND.conjE₂ (ClassND.ax List.mem_cons_self)))
  | .disj φ ψ => by
    obtain ⟨hφ1, hφ2⟩ := class_equiv φ
    obtain ⟨hψ1, hψ2⟩ := class_equiv ψ
    constructor
    · apply ClassND.impI
      apply ClassND.dne
      apply ClassND.impI
      apply ClassND.impE (ClassND.ax (List.mem_cons_of_mem _ List.mem_cons_self))
      apply ClassND.conjI
      · apply ClassND.impI
        exact ClassND.impE (ClassND.ax (List.mem_cons_of_mem _ List.mem_cons_self))
          (ClassND.disjI₁ (ClassND.impE (class_weak hφ1 (fun _ hx => nomatch hx)) (ClassND.ax List.mem_cons_self)))
      · apply ClassND.impI
        exact ClassND.impE (ClassND.ax (List.mem_cons_of_mem _ List.mem_cons_self))
          (ClassND.disjI₂ (ClassND.impE (class_weak hψ1 (fun _ hx => nomatch hx)) (ClassND.ax List.mem_cons_self)))
    · apply ClassND.impI
      apply ClassND.disjE (ClassND.ax List.mem_cons_self)
      · apply ClassND.impI
        exact ClassND.impE (ClassND.conjE₁ (ClassND.ax List.mem_cons_self))
          (ClassND.impE (class_weak hφ2 (fun _ hx => nomatch hx)) (ClassND.ax (List.mem_cons_of_mem _ List.mem_cons_self)))
      · apply ClassND.impI
        exact ClassND.impE (ClassND.conjE₂ (ClassND.ax List.mem_cons_self))
          (ClassND.impE (class_weak hψ2 (fun _ hx => nomatch hx)) (ClassND.ax (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem eval_gg (v : Nat → Bool) : ∀ φ : Formula, eval v (gg φ) = eval v φ
  | .var n => by simp [gg, neg, eval]
  | .bot => rfl
  | .imp φ ψ => by simp [gg, eval, eval_gg v φ, eval_gg v ψ]
  | .conj φ ψ => by simp [gg, eval, eval_gg v φ, eval_gg v ψ]
  | .disj φ ψ => by
    simp [gg, neg, eval, eval_gg v φ, eval_gg v ψ]

end OMA.P_mo_413669

theorem OMA.solution : type_of% @OMA.S_mo_413669.main :=
  ⟨fun _ _ => OMA.P_mo_413669.int_to_class,
   fun _ _ => OMA.P_mo_413669.class_to_int,
   OMA.P_mo_413669.class_equiv,
   fun φ => OMA.S_mo_413669.IntND.impI (OMA.P_mo_413669.int_gg_dne φ (OMA.S_mo_413669.IntND.ax List.mem_cons_self)),
   OMA.P_mo_413669.eval_gg⟩
