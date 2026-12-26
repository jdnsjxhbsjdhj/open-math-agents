import OMAStatements.S_mo_425625
import Mathlib

open CategoryTheory OMA.S_mo_425625

private lemma retract_arg {C : Type u} [Category.{v} C]
    {A B Z : C} {l : A ⟶ B} {i : A ⟶ Z} {p : Z ⟶ B}
    (hip : i ≫ p = l) (hlp : LLP l p) : IsRetract l i := by
  have hsq : i ≫ p = l ≫ 𝟙 B := by rw [hip, Category.comp_id]
  rcases hlp i (𝟙 B) hsq with ⟨r, hlr, hrp⟩
  exact ⟨𝟙 A, 𝟙 A, r, p, Category.id_comp _, hrp,
    by rw [Category.id_comp, hlr], by rw [Category.id_comp, hip]⟩

private lemma lifting_char {C : Type u} [Category.{v} C]
    (W Cof Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    (hM : IsModelStructure W Cof Fib) :
    (∀ {A B : C} (l : A ⟶ B), Cof l ↔ ∀ {X Y : C} (r : X ⟶ Y), W r → Fib r → LLP l r) ∧
    (∀ {A B : C} (l : A ⟶ B), (W l ∧ Cof l) ↔ ∀ {X Y : C} (r : X ⟶ Y), Fib r → LLP l r) := by
  constructor
  · intro A B l
    constructor
    · intro hl X Y r hr1 hr2; exact hM.lift_cof_acfib l r hl hr1 hr2
    · intro hllp
      rcases hM.factor_cof_acfib l with ⟨Z, i, p, hip, hi, hp1, hp2⟩
      exact hM.retract_Cof (retract_arg hip (hllp p hp1 hp2)) hi
  · intro A B l
    constructor
    · rintro ⟨hl1, hl2⟩ X Y r hr; exact hM.lift_accof_fib l r hl1 hl2 hr
    · intro hllp
      rcases hM.factor_accof_fib l with ⟨Z, i, p, hip, hi1, hi2, hp⟩
      have hret := retract_arg hip (hllp p hp)
      exact ⟨hM.retract_W hret hi1, hM.retract_Cof hret hi2⟩

private lemma adj_llp {M Alg : Type u} [Category.{v} M] [Category.{v} Alg]
    (F : M ⥤ Alg) (U : Alg ⥤ M) (adj : F ⊣ U)
    {A B : M} {X Y : Alg} (l : A ⟶ B) (r : X ⟶ Y) :
    LLP (F.map l) r ↔ LLP l (U.map r) := by
  constructor
  · intro h u v huv
    let u' : F.obj A ⟶ X := adj.homEquiv A X |>.symm u
    let v' : F.obj B ⟶ Y := adj.homEquiv B Y |>.symm v
    have hsq : u' ≫ r = F.map l ≫ v' := by
      apply (adj.homEquiv A Y).injective
      have h1 : adj.homEquiv A Y (u' ≫ r) = u ≫ U.map r := by
        rw [adj.homEquiv_naturality_right]; simp [u']
      have h2 : adj.homEquiv A Y (F.map l ≫ v') = l ≫ v := by
        rw [adj.homEquiv_naturality_left]; simp [v']
      rw [h1, h2, huv]
    rcases h u' v' hsq with ⟨h', hh1, hh2⟩
    refine ⟨adj.homEquiv B X h', ?_, ?_⟩
    · rw [← adj.homEquiv_naturality_left, hh1]; simp [u']
    · rw [← adj.homEquiv_naturality_right, hh2]; simp [v']
  · intro h u v huv
    let u' : A ⟶ U.obj X := adj.homEquiv A X u
    let v' : B ⟶ U.obj Y := adj.homEquiv B Y v
    have hsq : u' ≫ U.map r = l ≫ v' := by
      have h1 : adj.homEquiv A Y (u ≫ r) = u' ≫ U.map r := adj.homEquiv_naturality_right u r
      have h2 : adj.homEquiv A Y (F.map l ≫ v) = l ≫ v' := adj.homEquiv_naturality_left l v
      rw [← h1, ← h2, huv]
    rcases h u' v' hsq with ⟨h', hh1, hh2⟩
    refine ⟨(adj.homEquiv B X).symm h', ?_, ?_⟩
    · apply (adj.homEquiv A X).injective
      rw [adj.homEquiv_naturality_left]; simp [hh1, u']
    · apply (adj.homEquiv B Y).injective
      rw [adj.homEquiv_naturality_right]; simp [hh2, v']

theorem OMA.solution : type_of% @OMA.S_mo_425625.main := by
  refine ⟨lifting_char, adj_llp, ?_, ?_⟩
  · intro M Alg _ _ F U adj W_M Cof_M Fib_M W_A Cof_A Fib_A hMM hMA ⟨hW, hF⟩
    have hcharM := lifting_char W_M Cof_M Fib_M hMM
    have hcharA := lifting_char W_A Cof_A Fib_A hMA
    constructor
    · intro A B l hl
      rw [hcharA.1]
      intro X Y r hr1 hr2
      rw [adj_llp F U adj l r]
      exact (hcharM.1 l).mp hl (U.map r) ((hW r).mp hr1) ((hF r).mp hr2)
    · intro A B l hl1 hl2
      rw [hcharA.2]
      intro X Y r hr
      rw [adj_llp F U adj l r]
      exact (hcharM.2 l).mp ⟨hl1, hl2⟩ (U.map r) ((hF r).mp hr)
  · intro M Alg _ _ U initM initA Cof_M Cof_A hinit
    constructor
    · intro hstar
      exact hstar initA ⟨𝟙 initA, hinit⟩
    · rintro ⟨i0, hi0⟩ hUcof hcomp A ⟨iA, hiA⟩
      exact ⟨i0 ≫ U.map iA, hcomp i0 (U.map iA) hi0 (hUcof iA ⟨i0, hi0⟩ hiA)⟩
