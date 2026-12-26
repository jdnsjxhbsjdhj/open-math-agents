import OMAStatements.S_mo_478368

open CategoryTheory MonoidalCategory Category
open scoped MonObj

section

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] {A : C}

-- 先交换两个互不相交的收缩，再用配对的对称性把第二个收缩移到右侧。
set_option maxHeartbeats 1200000 in
private theorem opposite_contraction [BraidedCategory C] (d : A ⊗ A ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ A ⊗ A) (hs : (β_ A A).hom ≫ d = d)
    (ht : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ d ≫ (ρ_ A).hom = 𝟙 A) :
    (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ d ▷ A ≫ (λ_ A).hom = 𝟙 A := by
  let S := (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ d ▷ A ≫ (λ_ A).hom
  have hleft : S ▷ A ≫ d = d := by
    calc
      _ = 𝟙 (A ⊗ A) ⊗≫ (A ◁ c) ▷ A ⊗≫ (d ▷ (A ⊗ A) ≫ 𝟙_ C ◁ d) ⊗≫ 𝟙 (𝟙_ C) := by
        unfold S
        monoidal
      _ = A ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ d ≫ (ρ_ A).hom) ≫ d := by
        rw [← whisker_exchange]
        monoidal
      _ = d := by rw [ht, whiskerLeft_id, id_comp]
  have hright : A ◁ S ≫ d = d := by
    calc
      _ = A ◁ S ≫ (β_ A A).hom ≫ d := by rw [hs]
      _ = d := by rw [BraidedCategory.braiding_naturality_right_assoc, hleft, hs]
  change S = 𝟙 A
  calc
    S = S ≫ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ d ≫ (ρ_ A).hom) := by
      rw [ht, comp_id]
    _ = (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ (A ◁ S ≫ d) ≫ (ρ_ A).hom := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
      monoidal
    _ = 𝟙 A := by rw [hright, ht]

-- 将两侧的作用分别与第三个 A 配对。结合律把一次乘法移到收缩的输入端。
set_option maxHeartbeats 1200000 in
private theorem diagonal_balance [MonObj A] [ExactPairing A A]
    (d : A ⊗ A ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ A ⊗ A)
    (hd : ε_ A A = d)
    (ha : μ[A] ▷ A ≫ d = (α_ A A A).hom ≫ A ◁ μ[A] ≫ d)
    (ht : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ d ≫ (ρ_ A).hom = 𝟙 A) :
    (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
    (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  apply (tensorRightHomEquiv A A A A).symm.injective
  change ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ A ≫
      (α_ A A A).hom ≫ A ◁ ε_ A A ≫ (ρ_ A).hom =
    ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ A ≫
      (α_ A A A).hom ≫ A ◁ ε_ A A ≫ (ρ_ A).hom
  rw [hd]
  trans μ[A]
  · calc
      _ = 𝟙 (A ⊗ A) ⊗≫ c ▷ (A ⊗ A) ⊗≫ A ◁ (μ[A] ▷ A ≫ d) ⊗≫ 𝟙 A := by
        monoidal
      _ = 𝟙 (A ⊗ A) ⊗≫ (c ▷ (A ⊗ A) ≫ (A ⊗ A) ◁ μ[A]) ⊗≫ A ◁ d ⊗≫ 𝟙 A := by
        rw [ha]
        monoidal
      _ = μ[A] ≫ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ d ≫ (ρ_ A).hom) := by
        rw [← whisker_exchange]
        monoidal
      _ = μ[A] := by rw [ht, comp_id]
  · symm
    calc
      _ = 𝟙 (A ⊗ A) ⊗≫ (A ◁ c) ▷ A ⊗≫ (μ[A] ▷ (A ⊗ A) ≫ A ◁ d) ⊗≫ 𝟙 A := by
        monoidal
      _ = A ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ d ≫ (ρ_ A).hom) ≫ μ[A] := by
        rw [← whisker_exchange]
        monoidal
      _ = μ[A] := by rw [ht, whiskerLeft_id, id_comp]

-- 右乘一个类所得的自态射在单位上的值就是该类。
private theorem value_on_unit [MonObj A] (x : 𝟙_ C ⟶ A) :
    η[A] ≫ (ρ_ A).inv ≫ A ◁ x ≫ μ[A] = x := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, MonObj.one_mul]
  monoidal

end

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_478368.main := by
  intro C cat mon bra pre add A alg comm D c Δ T balance idx
  have compute : balance → T = (ρ_ A).inv ≫ A ◁ idx ≫ μ[A] := by
    intro h
    calc
      T = ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ A ◁ D ≫ (ρ_ A).hom := by
        simp only [T, Δ, whiskerLeft_comp, assoc]
      _ = (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ (μ[A] ▷ A ≫ A ◁ D) ≫ (ρ_ A).hom := by
        rw [h]
        simp only [assoc]
      _ = (ρ_ A).inv ≫ A ◁ idx ≫ μ[A] := by
        rw [← whisker_exchange]
        unfold idx
        monoidal
  have hs : (β_ A A).hom ≫ Δ = Δ := by
    unfold Δ
    rw [IsCommMonObj.mul_comm_assoc]
  have ha : μ[A] ▷ A ≫ Δ = (α_ A A A).hom ≫ A ◁ μ[A] ≫ Δ := by
    unfold Δ
    rw [MonObj.mul_assoc_assoc]
  have hop : T = 𝟙 A → (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ Δ ▷ A ≫ (λ_ A).hom = 𝟙 A :=
    opposite_contraction Δ c hs
  let pairing (ht : T = 𝟙 A) : ExactPairing A A :=
    { coevaluation' := c
      evaluation' := Δ
      coevaluation_evaluation' := by
        rw [Iso.eq_comp_inv, ← Iso.inv_comp_eq_id]
        simpa only [assoc] using hop ht
      evaluation_coevaluation' := by
        rw [Iso.eq_comp_inv, ← Iso.inv_comp_eq_id]
        simpa only [T, assoc] using ht }
  refine ⟨compute, ⟨?_, ?_⟩, ?_⟩
  · intro ht
    let exactPair := pairing ht
    have hb : balance := diagonal_balance Δ c rfl ha ht
    refine ⟨hb, ?_⟩
    have h := value_on_unit idx
    rw [← compute hb, ht, comp_id] at h
    exact h.symm
  · rintro ⟨hb, hi⟩
    rw [compute hb, hi, MonObj.mul_one, Iso.inv_hom_id]
  · intro ht
    refine ⟨hop ht, ?_⟩
    let exactPair := pairing ht
    intro B Y
    let e : (B ⟶ A ⊗ Y) ≃+ (A ⊗ B ⟶ Y) :=
      { (tensorLeftHomEquiv B A A Y).symm with
        map_add' := by
          intro f g
          change A ◁ (f + g) ≫ (α_ A A Y).inv ≫ Δ ▷ Y ≫ (λ_ Y).hom =
            (A ◁ f ≫ (α_ A A Y).inv ≫ Δ ▷ Y ≫ (λ_ Y).hom) +
            (A ◁ g ≫ (α_ A A Y).inv ≫ Δ ▷ Y ≫ (λ_ Y).hom)
          rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp] }
    exact ⟨e, fun _ => rfl, fun _ => rfl⟩
