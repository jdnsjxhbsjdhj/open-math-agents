import OMAStatements.S_mo_338618
import Mathlib

open CategoryTheory Opposite OMA.S_mo_338618

theorem OMA.solution : type_of% @OMA.S_mo_338618.main := by
  have hcomp_apply : ∀ {C : Type _} [Category C] (F : Cᵒᵖ ⥤ Type _) {A B D : C}
      (f : A ⟶ B) (g : B ⟶ D) (x : F.obj (op D)),
      F.map f.op (F.map g.op x) = F.map (f ≫ g).op x := by
    intro C _ F A B D f g x
    rw [op_comp, F.map_comp]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro C _ F X U P
    let toCech : MatchingFamily F (genSieve U) → CechSec F U P := fun m =>
      ⟨fun i => m.1 (U.map i) ⟨i, 𝟙 (U.obj i), Category.id_comp _⟩, fun i j => by
        have h1 := m.2 (U.map i) ⟨i, 𝟙 _, Category.id_comp _⟩ (P.p1 i j)
        have h2 := m.2 (U.map j) ⟨j, 𝟙 _, Category.id_comp _⟩ (P.p2 i j)
        rw [h1, h2]
        have hm_eq : ∀ {Y : C} {f₁ f₂ : Y ⟶ X} (hf₁ : (genSieve U).mem f₁)
            (hf₂ : (genSieve U).mem f₂), f₁ = f₂ → m.1 f₁ hf₁ = m.1 f₂ hf₂ := by
          rintro Y f₁ f₂ hf₁ hf₂ rfl; rfl
        exact hm_eq _ _ (P.comm i j)⟩
    let toMatch : CechSec F U P → MatchingFamily F (genSieve U) := fun c =>
      let val : ∀ {Y : C} (f : Y ⟶ X), (genSieve U).mem f → F.obj (op Y) := fun f hf =>
        let i := Classical.choose hf
        let g := Classical.choose (Classical.choose_spec hf)
        F.map g.op (c.1 i)
      have hval : ∀ {Y : C} (f : Y ⟶ X) (hf : (genSieve U).mem f) (i : U.I) (g : Y ⟶ U.obj i),
          g ≫ U.map i = f → val f hf = F.map g.op (c.1 i) := fun f hf i g hg => by
        dsimp only [val]
        let i₀ := Classical.choose hf
        let g₀ := Classical.choose (Classical.choose_spec hf)
        have hg₀ : g₀ ≫ U.map i₀ = f := Classical.choose_spec (Classical.choose_spec hf)
        rcases (P.univ i₀ i g₀ g (hg₀.trans hg.symm)).exists with ⟨t, ht1, ht2⟩
        calc F.map g₀.op (c.1 i₀)
            = F.map (t ≫ P.p1 i₀ i).op (c.1 i₀) := by rw [ht1]
          _ = F.map t.op (F.map (P.p1 i₀ i).op (c.1 i₀)) := (hcomp_apply F t (P.p1 i₀ i) _).symm
          _ = F.map t.op (F.map (P.p2 i₀ i).op (c.1 i)) := by rw [c.2 i₀ i]
          _ = F.map (t ≫ P.p2 i₀ i).op (c.1 i) := hcomp_apply F t (P.p2 i₀ i) _
          _ = F.map g.op (c.1 i) := by rw [ht2]
      ⟨val, fun f hf k => by
        rcases hf with ⟨i, g, hg⟩
        change F.map k.op (val f ⟨i, g, hg⟩) = val (k ≫ f) _
        rw [hval f ⟨i, g, hg⟩ i g hg, hval (k ≫ f) _ i (k ≫ g) (by rw [Category.assoc, hg])]
        exact hcomp_apply F k g (c.1 i)⟩
    have hmatch_cech : ∀ c : CechSec F U P, toCech (toMatch c) = c := fun c => by
      apply Subtype.ext; funext i
      dsimp only [toCech, toMatch]
      let i₀ := Classical.choose (⟨i, 𝟙 (U.obj i), Category.id_comp _⟩ : (genSieve U).mem (U.map i))
      let g₀ := Classical.choose (Classical.choose_spec (⟨i, 𝟙 (U.obj i), Category.id_comp _⟩ : (genSieve U).mem (U.map i)))
      have hg₀ : g₀ ≫ U.map i₀ = U.map i := Classical.choose_spec (Classical.choose_spec (⟨i, 𝟙 (U.obj i), Category.id_comp _⟩ : (genSieve U).mem (U.map i)))
      rcases (P.univ i₀ i g₀ (𝟙 (U.obj i)) (by rw [hg₀, Category.id_comp])).exists with ⟨t, ht1, ht2⟩
      calc F.map g₀.op (c.1 i₀)
          = F.map (t ≫ P.p1 i₀ i).op (c.1 i₀) := by rw [ht1]
        _ = F.map t.op (F.map (P.p1 i₀ i).op (c.1 i₀)) := (hcomp_apply F t (P.p1 i₀ i) _).symm
        _ = F.map t.op (F.map (P.p2 i₀ i).op (c.1 i)) := by rw [c.2 i₀ i]
        _ = F.map (t ≫ P.p2 i₀ i).op (c.1 i) := hcomp_apply F t (P.p2 i₀ i) _
        _ = F.map (𝟙 (U.obj i)).op (c.1 i) := by rw [ht2]
        _ = c.1 i := by rw [op_id, F.map_id]; rfl
    have hcech_match : ∀ m : MatchingFamily F (genSieve U), toMatch (toCech m) = m := fun m => by
      apply Subtype.ext; funext Y f hf
      dsimp only [toMatch, toCech]
      let i₀ := Classical.choose hf
      let g₀ := Classical.choose (Classical.choose_spec hf)
      have hg₀ : g₀ ≫ U.map i₀ = f := Classical.choose_spec (Classical.choose_spec hf)
      rw [m.2 (U.map i₀) ⟨i₀, 𝟙 _, Category.id_comp _⟩ g₀]
      have hm_eq : ∀ {Y : C} {f₁ f₂ : Y ⟶ X} (hf₁ : (genSieve U).mem f₁)
          (hf₂ : (genSieve U).mem f₂), f₁ = f₂ → m.1 f₁ hf₁ = m.1 f₂ hf₂ := by
        rintro Y f₁ f₂ hf₁ hf₂ rfl; rfl
      exact hm_eq _ _ hg₀
    let e : MatchingFamily F (genSieve U) ≃ CechSec F U P :=
      { toFun := toCech
        invFun := toMatch
        left_inv := hcech_match
        right_inv := hmatch_cech }
    have hcomp_eq : (fun (x : F.obj (op X)) =>
        (⟨fun i => F.map (U.map i).op x, fun i j => by
          change F.map (P.p1 i j).op (F.map (U.map i).op x) =
            F.map (P.p2 i j).op (F.map (U.map j).op x)
          rw [hcomp_apply F (P.p1 i j) (U.map i) x, P.comm i j, ← hcomp_apply F (P.p2 i j) (U.map j) x]⟩ : CechSec F U P)) =
      e ∘ (fun x => (⟨fun f _ => F.map f.op x, fun f _ g => hcomp_apply F g f x⟩ : MatchingFamily F (genSieve U))) := by
      funext x; apply Subtype.ext; funext i; rfl
    rw [hcomp_eq]
    exact (Function.Bijective.of_comp_iff' (Equiv.bijective e) _).symm
  · intro C _ F X U P R hR
    have heq_cond : ∀ s : ∀ i : U.I, F.obj (op (U.obj i)),
        (∀ i j : U.I, F.map (P.p1 i j).op (s i) = F.map (P.p2 i j).op (s j)) ↔
        (∀ (i j : U.I) (k : (R.ref i j).I),
          F.map ((R.ref i j).map k ≫ P.p1 i j).op (s i) =
          F.map ((R.ref i j).map k ≫ P.p2 i j).op (s j)) := fun s => by
      constructor
      · intro h i j k
        rw [← hcomp_apply F ((R.ref i j).map k) (P.p1 i j) (s i), h i j,
          hcomp_apply F ((R.ref i j).map k) (P.p2 i j) (s j)]
      · intro h i j
        apply (hR i j).1
        apply Subtype.ext; funext Y f hf
        rcases hf with ⟨k, g, hg⟩
        dsimp only
        rw [← hg, ← hcomp_apply F g ((R.ref i j).map k) _, ← hcomp_apply F g ((R.ref i j).map k) _,
          hcomp_apply F ((R.ref i j).map k) (P.p1 i j) _, hcomp_apply F ((R.ref i j).map k) (P.p2 i j) _,
          h i j k]
    let e : CechSec F U P ≃ HyperSec F U P R :=
      { toFun := fun ⟨s, hs⟩ => ⟨s, (heq_cond s).mp hs⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, (heq_cond s).mpr hs⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    refine ⟨⟨e⟩, ?_⟩
    have hcech_iff : IsSheafForSieve F (genSieve U) ↔ Function.Bijective (fun (x : F.obj (op X)) =>
        (⟨fun i => F.map (U.map i).op x, fun i j => by
          change F.map (P.p1 i j).op (F.map (U.map i).op x) =
            F.map (P.p2 i j).op (F.map (U.map j).op x)
          rw [hcomp_apply F (P.p1 i j) (U.map i) x, P.comm i j, ← hcomp_apply F (P.p2 i j) (U.map j) x]⟩ : CechSec F U P)) := by
      -- Reuse exact matching-family equivalence
      let toCech : MatchingFamily F (genSieve U) → CechSec F U P := fun m =>
        ⟨fun i => m.1 (U.map i) ⟨i, 𝟙 _, Category.id_comp _⟩, fun i j => by
          rw [m.2 (U.map i) ⟨i, 𝟙 _, Category.id_comp _⟩ (P.p1 i j),
            m.2 (U.map j) ⟨j, 𝟙 _, Category.id_comp _⟩ (P.p2 i j)]
          have hm_eq : ∀ {Y : C} {f₁ f₂ : Y ⟶ X} (hf₁ : (genSieve U).mem f₁)
              (hf₂ : (genSieve U).mem f₂), f₁ = f₂ → m.1 f₁ hf₁ = m.1 f₂ hf₂ := by
            rintro Y f₁ f₂ hf₁ hf₂ rfl; rfl
          exact hm_eq _ _ (P.comm i j)⟩
      let toMatch : CechSec F U P → MatchingFamily F (genSieve U) := fun c =>
        let val : ∀ {Y : C} (f : Y ⟶ X), (genSieve U).mem f → F.obj (op Y) := fun f hf =>
          F.map (Classical.choose (Classical.choose_spec hf)).op (c.1 (Classical.choose hf))
        have hval : ∀ {Y : C} (f : Y ⟶ X) (hf : (genSieve U).mem f) (i : U.I) (g : Y ⟶ U.obj i),
            g ≫ U.map i = f → val f hf = F.map g.op (c.1 i) := fun f hf i g hg => by
          dsimp only [val]
          let i₀ := Classical.choose hf
          let g₀ := Classical.choose (Classical.choose_spec hf)
          have hg₀ : g₀ ≫ U.map i₀ = f := Classical.choose_spec (Classical.choose_spec hf)
          rcases (P.univ i₀ i g₀ g (hg₀.trans hg.symm)).exists with ⟨t, ht1, ht2⟩
          calc F.map g₀.op (c.1 i₀)
              = F.map (t ≫ P.p1 i₀ i).op (c.1 i₀) := by rw [ht1]
            _ = F.map t.op (F.map (P.p1 i₀ i).op (c.1 i₀)) := (hcomp_apply F t (P.p1 i₀ i) _).symm
            _ = F.map t.op (F.map (P.p2 i₀ i).op (c.1 i)) := by rw [c.2 i₀ i]
            _ = F.map (t ≫ P.p2 i₀ i).op (c.1 i) := hcomp_apply F t (P.p2 i₀ i) _
            _ = F.map g.op (c.1 i) := by rw [ht2]
        ⟨val, fun f hf k => by
          rcases hf with ⟨i, g, hg⟩
          change F.map k.op (val f ⟨i, g, hg⟩) = val (k ≫ f) _
          rw [hval f ⟨i, g, hg⟩ i g hg, hval (k ≫ f) _ i (k ≫ g) (by rw [Category.assoc, hg])]
          exact hcomp_apply F k g (c.1 i)⟩
      let ec : MatchingFamily F (genSieve U) ≃ CechSec F U P :=
        { toFun := toCech
          invFun := toMatch
          left_inv := fun m => by
            apply Subtype.ext; funext Y f hf
            dsimp only [toMatch, toCech]
            let i₀ := Classical.choose hf
            let g₀ := Classical.choose (Classical.choose_spec hf)
            rw [m.2 (U.map i₀) ⟨i₀, 𝟙 _, Category.id_comp _⟩ g₀]
            have hm_eq : ∀ {Y : C} {f₁ f₂ : Y ⟶ X} (hf₁ : (genSieve U).mem f₁)
                (hf₂ : (genSieve U).mem f₂), f₁ = f₂ → m.1 f₁ hf₁ = m.1 f₂ hf₂ := by
              rintro Y f₁ f₂ hf₁ hf₂ rfl; rfl
            exact hm_eq _ _ (Classical.choose_spec (Classical.choose_spec hf))
          right_inv := fun c => by
            apply Subtype.ext; funext i
            dsimp only [toCech, toMatch]
            let i₀ := Classical.choose (⟨i, 𝟙 (U.obj i), Category.id_comp _⟩ : (genSieve U).mem (U.map i))
            let g₀ := Classical.choose (Classical.choose_spec (⟨i, 𝟙 (U.obj i), Category.id_comp _⟩ : (genSieve U).mem (U.map i)))
            have hg₀ : g₀ ≫ U.map i₀ = U.map i := Classical.choose_spec (Classical.choose_spec (⟨i, 𝟙 (U.obj i), Category.id_comp _⟩ : (genSieve U).mem (U.map i)))
            rcases (P.univ i₀ i g₀ (𝟙 (U.obj i)) (by rw [hg₀, Category.id_comp])).exists with ⟨t, ht1, ht2⟩
            calc F.map g₀.op (c.1 i₀)
                = F.map (t ≫ P.p1 i₀ i).op (c.1 i₀) := by rw [ht1]
              _ = F.map t.op (F.map (P.p1 i₀ i).op (c.1 i₀)) := (hcomp_apply F t (P.p1 i₀ i) _).symm
              _ = F.map t.op (F.map (P.p2 i₀ i).op (c.1 i)) := by rw [c.2 i₀ i]
              _ = F.map (t ≫ P.p2 i₀ i).op (c.1 i) := hcomp_apply F t (P.p2 i₀ i) _
              _ = F.map (𝟙 (U.obj i)).op (c.1 i) := by rw [ht2]
              _ = c.1 i := by rw [op_id, F.map_id]; rfl }
      have hcomp_eq : (fun (x : F.obj (op X)) =>
          (⟨fun i => F.map (U.map i).op x, fun i j => by
            change F.map (P.p1 i j).op (F.map (U.map i).op x) =
              F.map (P.p2 i j).op (F.map (U.map j).op x)
            rw [hcomp_apply F (P.p1 i j) (U.map i) x, P.comm i j, ← hcomp_apply F (P.p2 i j) (U.map j) x]⟩ : CechSec F U P)) =
        ec ∘ (fun x => (⟨fun f _ => F.map f.op x, fun f _ g => hcomp_apply F g f x⟩ : MatchingFamily F (genSieve U))) := by
        funext x; apply Subtype.ext; funext i; rfl
      rw [hcomp_eq]
      exact (Function.Bijective.of_comp_iff' (Equiv.bijective ec) _).symm
    rw [hcech_iff]
    exact (Function.Bijective.of_comp_iff' (Equiv.bijective e) _).symm
  · intro C _ F X
    constructor
    · intro x y h
      have h1 := congrArg (fun m : MatchingFamily F ⟨fun _ => True, fun _ _ _ => trivial⟩ =>
        m.1 (𝟙 X) trivial) h
      dsimp only at h1
      rw [op_id, F.map_id] at h1
      exact h1
    · intro m
      refine ⟨m.1 (𝟙 X) trivial, ?_⟩
      apply Subtype.ext; funext Y f _
      dsimp only
      have h := m.2 (𝟙 X) trivial f
      simpa only [Category.comp_id] using h
