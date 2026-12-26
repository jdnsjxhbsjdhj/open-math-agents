import Mathlib

open CategoryTheory

/- Descent cohomology in all degrees for a comonad T on a preadditive category and a comodule b. The cochains in degree n are the maps b to T^n b. The differential squares to zero, degree zero cocycles are the comodule endomorphisms, and cofree comodules have vanishing cohomology in positive degrees. -/
namespace OMA.S_mo_152381

variable {C : Type} [Category C] [Preadditive C] (T : Comonad C)

abbrev pow (b : C) : ℕ → C
  | 0 => b
  | n + 1 => T.obj (pow b n)

def comult (X : C) : T.obj X ⟶ T.obj (T.obj X) := T.δ.app X

/-- Alternating sum of the inner and last cofaces. -/
def face (b : C) (θ : b ⟶ T.obj b) : (n : ℕ) → (pow T b n ⟶ pow T b (n + 1))
  | 0 => θ
  | n + 1 => comult T (pow T b n) - T.map (face b θ n)

def d (b : C) (θ : b ⟶ T.obj b) (n : ℕ) (f : b ⟶ pow T b n) : b ⟶ pow T b (n + 1) :=
  θ ≫ T.map f - f ≫ face T b θ n

theorem main : ∀ (C : Type) [Category C] [Preadditive C] (T : Comonad C) [T.toFunctor.Additive],
    (∀ (b : C) (θ : b ⟶ T.obj b), θ ≫ T.ε.app b = 𝟙 b →
      θ ≫ T.δ.app b = θ ≫ T.map θ →
      (∀ (n : ℕ) (f : b ⟶ pow T b n), d T b θ (n + 1) (d T b θ n f) = 0) ∧
      (∀ f : b ⟶ b, d T b θ 0 f = 0 ↔ θ ≫ T.map f = f ≫ θ)) ∧
    (∀ (a : C) (n : ℕ) (f : T.obj a ⟶ pow T (T.obj a) (n + 1)),
      d T (T.obj a) (T.δ.app a) (n + 1) f = 0 →
        ∃ g : T.obj a ⟶ pow T (T.obj a) n, d T (T.obj a) (T.δ.app a) n g = f) := by
  sorry

end OMA.S_mo_152381
