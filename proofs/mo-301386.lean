import OMAStatements.S_mo_301386

open CategoryTheory Limits Pretriangulated

section
variable {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] {f : A →+ B} {g : B →+ D} (h : f.range = g.ker)
include h

theorem L (s : Subsingleton A) : Function.Injective g :=
  (injective_iff_map_eq_zero g).2 fun x hx => by obtain ⟨a, rfl⟩ := h.ge hx; simp [Subsingleton.elim a 0]

theorem R (s : Subsingleton D) : Function.Surjective f := fun b => h.ge (Subsingleton.elim _ _)

theorem Fi (a : Finite A) (d : Finite D) : Finite B := by
  have : Finite f.range := Set.finite_range _
  have : Finite (B ⧸ f.range) := by
    rw [h]
    exact .of_equiv _ (QuotientAddGroup.quotientKerEquivRange _).toEquiv.symm
  exact .of_addSubgroup_quotient (H := f.range)
end

theorem OMA.solution : type_of% @OMA.S_mo_301386.main := by
  intro C _ _ _ _ _ _ T hT W
  let F := preadditiveCoyoneda.obj (.op W)
  have h₁ (n : ℤ) := (F.homologySequence_exact₂ T hT n).ab_range_eq_ker
  have h₂ (n : ℤ) := (F.homologySequence_exact₃ T hT n _ rfl).ab_range_eq_ker
  have h₃ (n : ℤ) := (F.homologySequence_exact₁ T hT n _ rfl).ab_range_eq_ker
  exact ⟨fun n => ((F.shift n).map T.mor₁).hom, fun n => ((F.shift n).map T.mor₂).hom,
    fun n => (F.homologySequenceδ T n (n + 1) rfl).hom, fun _ _ => rfl, fun _ _ => rfl,
    fun n f => preadditiveCoyoneda_homologySequenceδ_apply T n _ rfl f, h₁, h₂, h₃,
    fun h n => ⟨sub_add_cancel n 1 ▸ L (h₃ (n - 1)) (h (n - 1)), R (h₁ n) (h n)⟩,
    fun h n => ⟨L (h₂ n) (h n), R (h₃ n) (h (n + 1))⟩,
    fun h n => ⟨L (h₁ n) (h n), R (h₂ n) (h (n + 1))⟩,
    fun b d n => sub_add_cancel n 1 ▸ Fi (h₃ (n - 1)) (d (n - 1)) (b (n - 1 + 1)),
    fun a d n => Fi (h₁ n) (a n) (d n),
    fun a b n => Fi (h₂ n) (b n) (a (n + 1))⟩
