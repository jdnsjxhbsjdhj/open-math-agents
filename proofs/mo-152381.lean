import OMAStatements.S_mo_152381
import Mathlib

open CategoryTheory OMA.S_mo_152381

namespace OMA_Helpers

variable {C : Type} [Category C] [Preadditive C] (T : Comonad C)

def ep (X : C) : T.obj X ⟶ X := T.ε.app X

lemma face_succ (b : C) (θ : b ⟶ T.obj b) (n : ℕ) :
    face T b θ (n + 1) = comult T (pow T b n) - T.map (face T b θ n) := rfl

lemma nat {X Y : C} (f : X ⟶ Y) :
    T.map f ≫ comult T Y = comult T X ≫ T.map (T.map f) := T.δ.naturality f

lemma coas (X : C) :
    comult T X ≫ T.map (comult T X) = comult T X ≫ comult T (T.obj X) := T.coassoc X

lemma counit (X : C) : comult T X ≫ T.map (ep T X) = 𝟙 (T.obj X) := T.right_counit X

variable [T.toFunctor.Additive]

lemma face_face (b : C) (θ : b ⟶ T.obj b) (h : θ ≫ comult T b = θ ≫ T.map θ) (n : ℕ) :
    face T b θ n ≫ face T b θ (n + 1) = 0 := by
  induction n with
  | zero =>
    change θ ≫ (comult T b - T.map θ) = 0
    rw [Preadditive.comp_sub, h, sub_self]
  | succ n ih =>
    have h1 : T.map (face T b θ n) ≫ T.map (face T b θ (n + 1)) = 0 := by
      rw [← T.map_comp, ih, T.map_zero]
    have h2 : comult T (pow T b n) ≫ T.map (face T b θ (n + 1)) =
        comult T (pow T b n) ≫ comult T (T.obj (pow T b n))
          - T.map (face T b θ n) ≫ comult T (pow T b (n + 1)) := by
      rw [face_succ, T.map_sub, Preadditive.comp_sub, nat, coas]
    change (comult T (pow T b n) - T.map (face T b θ n)) ≫
      (comult T (pow T b (n + 1)) - T.map (face T b θ (n + 1))) = 0
    rw [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.sub_comp, h1, h2, sub_zero]
    exact sub_self _

def s (a : C) : (n : ℕ) → (pow T (T.obj a) (n + 1) ⟶ pow T (T.obj a) n)
  | 0 => T.map (ep T a)
  | n + 1 => T.map (s a n)

lemma face_s (a : C) (n : ℕ) :
    face T (T.obj a) (comult T a) (n + 1) ≫ s T a (n + 1) =
      s T a n ≫ face T (T.obj a) (comult T a) n + ((-1 : ℤ) ^ (n + 1)) • 𝟙 _ := by
  induction n with
  | zero =>
    change (comult T (T.obj a) - T.map (comult T a)) ≫ T.map (T.map (ep T a)) =
      T.map (ep T a) ≫ comult T a + ((-1 : ℤ) ^ (0 + 1)) • 𝟙 (T.obj (T.obj a))
    rw [Preadditive.sub_comp, nat, ← T.map_comp, counit, T.map_id]
    simp [sub_eq_add_neg]
  | succ n ih =>
    have h1 : T.map (face T (T.obj a) (comult T a) (n + 1)) ≫ T.map (s T a (n + 1)) =
        T.map (s T a n) ≫ T.map (face T (T.obj a) (comult T a) n)
          + ((-1 : ℤ) ^ (n + 1)) • 𝟙 (T.obj (pow T (T.obj a) (n + 1))) := by
      rw [← T.map_comp, ih, T.map_add, T.map_comp, T.map_zsmul, T.map_id]
    change (comult T (T.obj (pow T (T.obj a) n)) - T.map (face T (T.obj a) (comult T a) (n + 1))) ≫
        T.map (s T a (n + 1)) = T.map (s T a n) ≫
        (comult T (pow T (T.obj a) n) - T.map (face T (T.obj a) (comult T a) n))
        + ((-1 : ℤ) ^ (n + 1 + 1)) • 𝟙 (T.obj (pow T (T.obj a) (n + 1)))
    rw [Preadditive.sub_comp, h1, Preadditive.comp_sub, nat, pow_succ (-1 : ℤ) (n + 1),
      mul_neg_one, neg_smul]
    change comult T (T.obj (pow T (T.obj a) n)) ≫ T.map (T.map (s T a n)) - _ = _
    abel

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_152381.main := by
  intro C _ _ T _
  refine ⟨fun b θ _ h => ⟨fun n f => ?_, fun f => ?_⟩, fun a n f hf => ?_⟩
  · replace h : θ ≫ comult T b = θ ≫ T.map θ := h
    have h1 : f ≫ face T b θ n ≫ face T b θ (n + 1) = 0 := by
      rw [face_face T b θ h, Limits.comp_zero]
    have h2 : θ ≫ T.map f ≫ comult T (pow T b n) = θ ≫ T.map θ ≫ T.map (T.map f) := by
      rw [nat, ← Category.assoc, h, Category.assoc]
    change θ ≫ T.map (θ ≫ T.map f - f ≫ face T b θ n)
      - (θ ≫ T.map f - f ≫ face T b θ n) ≫ face T b θ (n + 1) = 0
    rw [Preadditive.sub_comp, Category.assoc f, h1, face_succ, T.map_sub, T.map_comp, T.map_comp,
      Preadditive.comp_sub, Category.assoc, Preadditive.comp_sub, Preadditive.comp_sub, h2]
    simp
  · exact sub_eq_zero
  · refine ⟨((-1 : ℤ) ^ (n + 1)) • (f ≫ s T a n), ?_⟩
    have h1 : comult T a ≫ T.map f = f ≫ face T (T.obj a) (comult T a) (n + 1) :=
      sub_eq_zero.mp hf
    have h2 : comult T a ≫ T.map (f ≫ s T a n) =
        f ≫ s T a n ≫ face T (T.obj a) (comult T a) n + ((-1 : ℤ) ^ (n + 1)) • f := by
      have h3 := congrArg (fun k => f ≫ k) (face_s T a n)
      simp only [Preadditive.comp_add, Preadditive.comp_zsmul, Category.comp_id] at h3
      rw [← h3, T.map_comp, ← Category.assoc, h1, Category.assoc]
      rfl
    change comult T a ≫ T.map (((-1 : ℤ) ^ (n + 1)) • (f ≫ s T a n))
      - (((-1 : ℤ) ^ (n + 1)) • (f ≫ s T a n)) ≫ face T (T.obj a) (comult T a) n = f
    rw [T.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp, h2, Category.assoc,
      smul_add, add_sub_cancel_left, smul_smul, ← mul_pow]
    simp
