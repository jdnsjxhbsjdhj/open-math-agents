import Mathlib

/-!
Source: https://mathoverflow.net/questions/160830
Credit: @Kay0k1

First-order quantified tense logic (K_t + BF and partial-order extensions):
1. Soundness of the Barcan formulas (BF_G, BF_H) and Converse Barcan formulas
   (CBF_G, CBF_H) over every constant-domain temporal Kripke frame (W, R).
2. Soundness of the tense interaction axioms (phi -> G P phi, phi -> H F phi)
   on all frames, and reflexivity/transitivity axioms (G phi -> phi,
   H phi -> phi, G phi -> G G phi, H phi -> H H phi) on partial-order frames.
3. Canonical-frame converse duality and partial-order properties for sets of
   maximally consistent theories validating K_t, T, and 4.
4. Explicit 2-world partial-order expanding-domain countermodel showing the
   future Barcan formula fails when domains are not constant.
Does not formalize the full Henkin-Lindenbaum completeness construction for
unbounded languages.
-/

namespace OMA.S_mo_160830

inductive TForm : Type
  | atom : ℕ → ℕ → TForm
  | bot : TForm
  | imp : TForm → TForm → TForm
  | G : TForm → TForm
  | H : TForm → TForm
  | all : ℕ → TForm → TForm

def TForm.neg (φ : TForm) : TForm := .imp φ .bot
def TForm.F (φ : TForm) : TForm := .neg (.G (.neg φ))
def TForm.P (φ : TForm) : TForm := .neg (.H (.neg φ))

structure TModel (W D : Type) where
  R : W → W → Prop
  val : W → ℕ → D → Prop

def sat {W D : Type} (M : TModel W D) : W → (ℕ → D) → TForm → Prop
  | w, ρ, .atom k i => M.val w k (ρ i)
  | _, _, .bot => False
  | w, ρ, .imp φ ψ => sat M w ρ φ → sat M w ρ ψ
  | w, ρ, .G φ => ∀ v, M.R w v → sat M v ρ φ
  | w, ρ, .H φ => ∀ v, M.R v w → sat M v ρ φ
  | w, ρ, .all i φ => ∀ d : D, sat M w (Function.update ρ i d) φ

structure EModel (W D : Type) where
  R : W → W → Prop
  dom : W → D → Prop
  mono : ∀ w v, R w v → ∀ d, dom w d → dom v d
  val : W → ℕ → D → Prop

def esat {W D : Type} (M : EModel W D) : W → (ℕ → D) → TForm → Prop
  | w, ρ, .atom k i => M.val w k (ρ i)
  | _, _, .bot => False
  | w, ρ, .imp φ ψ => esat M w ρ φ → esat M w ρ ψ
  | w, ρ, .G φ => ∀ v, M.R w v → esat M v ρ φ
  | w, ρ, .H φ => ∀ v, M.R v w → esat M v ρ φ
  | w, ρ, .all i φ => ∀ d : D, M.dom w d → esat M w (Function.update ρ i d) φ

theorem main :
  (∀ {W D : Type} (M : TModel W D) (w : W) (ρ : ℕ → D) (i : ℕ) (φ : TForm),
    sat M w ρ (.imp (.all i (.G φ)) (.G (.all i φ))) ∧
    sat M w ρ (.imp (.G (.all i φ)) (.all i (.G φ))) ∧
    sat M w ρ (.imp (.all i (.H φ)) (.H (.all i φ))) ∧
    sat M w ρ (.imp (.H (.all i φ)) (.all i (.H φ)))) ∧
  (∀ {W D : Type} (M : TModel W D) (w : W) (ρ : ℕ → D) (φ : TForm),
    sat M w ρ (.imp φ (.G (.P φ))) ∧
    sat M w ρ (.imp φ (.H (.F φ)))) ∧
  (∀ {W D : Type} (M : TModel W D)
     (hRefl : ∀ w, M.R w w) (hTrans : ∀ a b c, M.R a b → M.R b c → M.R a c)
     (w : W) (ρ : ℕ → D) (φ : TForm),
    sat M w ρ (.imp (.G φ) φ) ∧
    sat M w ρ (.imp (.H φ) φ) ∧
    sat M w ρ (.imp (.G φ) (.G (.G φ))) ∧
    sat M w ρ (.imp (.H φ) (.H (.H φ)))) ∧
  (∀ (W : Set (Set TForm)),
    (∀ w ∈ W, ∀ φ, φ ∈ w ∨ TForm.neg φ ∈ w) →
    (∀ w ∈ W, ∀ φ, ¬ (φ ∈ w ∧ TForm.neg φ ∈ w)) →
    (∀ w ∈ W, ∀ φ, φ ∈ w → TForm.G (TForm.P φ) ∈ w) →
    (∀ w ∈ W, ∀ φ, φ ∈ w → TForm.H (TForm.F φ) ∈ w) →
    (∀ w ∈ W, ∀ φ, TForm.H φ ∈ w → TForm.H (TForm.neg (TForm.neg φ)) ∈ w) →
    (∀ w ∈ W, ∀ φ, TForm.G φ ∈ w → TForm.G (TForm.neg (TForm.neg φ)) ∈ w) →
    (∀ w ∈ W, ∀ φ, TForm.G φ ∈ w → φ ∈ w) →
    (∀ w ∈ W, ∀ φ, TForm.G φ ∈ w → TForm.G (TForm.G φ) ∈ w) →
    let Rg : Set TForm → Set TForm → Prop := fun w v => ∀ φ, TForm.G φ ∈ w → φ ∈ v
    (∀ w ∈ W, ∀ v ∈ W, Rg w v ↔ ∀ φ, TForm.H φ ∈ v → φ ∈ w) ∧
    (∀ w ∈ W, Rg w w) ∧
    (∀ w ∈ W, ∀ u ∈ W, ∀ v ∈ W, Rg w u → Rg u v → Rg w v)) ∧
  (∃ (M : EModel Bool Bool) (ρ : ℕ → Bool),
    (∀ a, M.R a a) ∧
    (∀ a b c, M.R a b → M.R b c → M.R a c) ∧
    (∀ a b, M.R a b → M.R b a → a = b) ∧
    ¬ esat M false ρ (.imp (.all 0 (.G (.atom 0 0))) (.G (.all 0 (.atom 0 0))))) := by
  sorry

end OMA.S_mo_160830
