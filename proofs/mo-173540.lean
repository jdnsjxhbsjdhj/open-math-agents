import OMAStatements.S_mo_173540
import Mathlib.Order.Zorn

/-!
# Disproof of MathOverflow 173540

We disprove Mike Shulman's question asking whether simplicial `(∞,1)`-localization
commutes with functor categories whenever `(C, W)` satisfies 2-out-of-6 and admits a
Dwyer–Hirschhorn–Kan–Smith (DHKS) functorial 3-arrow calculus.

## Counterexample
* `C2`: objects `ℕ`, morphisms `m ⟶ n` given by `{ bit : Bool // m < n ∨ (m = n ∧ bit = false) }`
  with composition by addition in `ℤ/2ℤ` (`Bool.xor`).
* `W2 = ⊤` (all morphisms of `C2`). `W2` is multiplicative, satisfies 2-out-of-6, and admits
  a strict DHKS functorial 3-arrow calculus with `U2 = W2 = ⊤` and `V2` the identity morphisms:
  functorial factorization `w = w ≫ 𝟙 Y`, functorial right Ore on `V2`, and functorial left Ore
  on `U2` with apex `X + Y + X' + 1`, `inl.bit = f.bit`, `inr.bit = u.bit`, and functorial apex
  map `αX.bit ⊕ αY.bit ⊕ αX'.bit`.
* `D2 = B(ℤ/2ℤ)` (single object with endomorphism monoid `ℤ/2ℤ`) and projection `pi2 : C2 ⥤ D2`.
* Via the mapping cylinder `M2 = Option ℕ` (`pi2 = inclC2 ⋙ retrM2`), a well-founded 3-Nat
  lexicographic discrete Morse pairing of `nerve M2 \ nerve C2` using only inner horns and
  Joyal special left horns (proved here in all dimensions), and Gabriel–Zisman prism-horn
  extensions, `nerve pi2 : nerve C2 ⟶ nerve D2` is an `(∞,1)`-localization `L(C2, W2) = nerve D2`.
* Because every endomorphism in `C2` is an identity, `D2 ⥤ C2` is strictly isomorphic to `C2`
  identifying `objectwise W2 D2 = ⊤` with `W2 = ⊤`, so `L(C2^{D2}, W2^{D2}) = nerve D2`.
* However `Fun(nerve D2, nerve D2) ≅ nerve (D2 ⥤ D2)`, and `D2 ⥤ D2` has two non-isomorphic
  objects (the trivial endofunctor and the identity), while `D2` has only one; hence `nerve D2`
  and `Fun(nerve D2, nerve D2)` are not categorically equivalent as quasi-categories.
-/

open CategoryTheory Simplicial SSet MonoidalCategory

namespace OMA.P_mo_173540
open scoped Classical
open OMA.S_mo_173540

namespace M5

/-! ### Section 5. The counterexample `(C₂, W₂ = ⊤)` and `D₂ = B(ℤ/2ℤ)` -/

/-- A self-contained two-element group `ℤ/2ℤ` encoded via `Bool` with XOR (`Bool.xor`),
keeping Mathlib imports completely minimal. -/
def z2Add : Bool → Bool → Bool := Bool.xor

lemma z2Add_assoc (a b c : Bool) : z2Add (z2Add a b) c = z2Add a (z2Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma z2Add_comm (a b : Bool) : z2Add a b = z2Add b a := by
  cases a <;> cases b <;> rfl

lemma z2Add_false (a : Bool) : z2Add a false = a := by cases a <;> rfl
lemma false_z2Add (a : Bool) : z2Add false a = a := by cases a <;> rfl
lemma z2Add_self (a : Bool) : z2Add a a = false := by cases a <;> rfl

/-- The category `C₂`: objects are `ℕ`, morphisms `m ⟶ n` are elements `e : Bool` (`ℤ/2ℤ`)
with `m < n` or `(m = n ∧ e = false)`, composed by XOR. Every object has only the identity
endomorphism, while `C₂` deloops `ℤ/2ℤ` and admits a functorial DHKS 3-arrow calculus. -/
abbrev C2 : Type := ℕ

structure C2Hom (m n : C2) where
  bit : Bool
  valid : m < n ∨ (m = n ∧ bit = false)

instance instSmallCategoryC2 : SmallCategory C2 where
  Hom := C2Hom
  id n := ⟨false, Or.inr ⟨rfl, rfl⟩⟩
  comp {a b c} f g :=
    ⟨z2Add f.bit g.bit, by
      rcases f.valid with hab | ⟨rfl, hf⟩
      · rcases g.valid with hbc | ⟨rfl, _⟩
        · exact Or.inl (Nat.lt_trans hab hbc)
        · exact Or.inl hab
      · rcases g.valid with hbc | ⟨rfl, hg⟩
        · exact Or.inl hbc
        · exact Or.inr ⟨rfl, by rw [hf, hg]; rfl⟩⟩
  id_comp f := by cases f; simp [false_z2Add]
  comp_id f := by cases f; simp [z2Add_false]
  assoc f g h := by
    change C2Hom.mk (z2Add (z2Add f.bit g.bit) h.bit) _ =
      C2Hom.mk (z2Add f.bit (z2Add g.bit h.bit)) _
    congr 1; exact z2Add_assoc f.bit g.bit h.bit

lemma c2Hom_ext {m n : C2} {f g : m ⟶ n} (h : f.bit = g.bit) : f = g := by
  cases f; cases g; simp at h; subst h; rfl

lemma c2_end_eq_id (n : C2) (f : n ⟶ n) : f = 𝟙 n := by
  apply c2Hom_ext
  rcases f.valid with hlt | ⟨_, hf⟩
  · exact absurd hlt (lt_irrefl n)
  · exact hf

lemma c2_le_of_hom {m n : C2} (f : m ⟶ n) : m ≤ n := by
  rcases f.valid with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h

/-- The weak equivalences `W₂ = ⊤` (all morphisms of `C₂`), `U₂ = ⊤`, `V₂ = isId`. -/
def W2 : MorphismProperty C2 := fun _ _ _ => True
def U2 : MorphismProperty C2 := fun _ _ _ => True
def V2 : MorphismProperty C2 := fun X Y f => ∃ h : X = Y, f = eqToHom h

lemma W2_isMultiplicative : W2.IsMultiplicative where
  id_mem _ := trivial
  comp_mem _ _ _ _ := trivial

lemma U2_isMultiplicative : U2.IsMultiplicative := W2_isMultiplicative

lemma V2_isMultiplicative : V2.IsMultiplicative where
  id_mem X := ⟨rfl, rfl⟩
  comp_mem {X Y Z} f g hf hg := by
    rcases hf with ⟨rfl, rfl⟩
    rcases hg with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩

/-- Functorial left Ore apex `X + Y + X' + 1` and induced morphism on spans. -/
lemma c2_leftOre_comm {X Y X' : C2} (u : X ⟶ Y) (f : X ⟶ X') :
    (u ≫ (⟨f.bit, Or.inl (by change _ < (_ : ℕ); omega)⟩ : Y ⟶ X + Y + X' + 1)) =
      (f ≫ (⟨u.bit, Or.inl (by change _ < (_ : ℕ); omega)⟩ : X' ⟶ X + Y + X' + 1)) :=
  c2Hom_ext (z2Add_comm u.bit f.bit)

def c2_leftOre_map {X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C2}
    (αX : X₀ ⟶ X₁) (αY : Y₀ ⟶ Y₁) (αX' : X'₀ ⟶ X'₁) :
    (X₀ + Y₀ + X'₀ + 1 : C2) ⟶ (X₁ + Y₁ + X'₁ + 1 : C2) :=
  ⟨z2Add (z2Add αX.bit αY.bit) αX'.bit, by
    have hX := c2_le_of_hom αX
    have hY := c2_le_of_hom αY
    have hX' := c2_le_of_hom αX'
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_succ
        (Nat.add_le_add (Nat.add_le_add hX hY) hX')) with heq | hlt
    · have h1 : X₀ + Y₀ ≤ X₁ + Y₁ := Nat.add_le_add hX hY
      have eX' : X'₀ = X'₁ := Nat.le_antisymm hX' (by
        have := Nat.succ.inj heq; exact Nat.le_of_add_le_add_left (a := X₀ + Y₀)
          (by calc X₀ + Y₀ + X'₁ ≤ X₁ + Y₁ + X'₁ := Nat.add_le_add_right h1 _
                _ = X₀ + Y₀ + X'₀ := this.symm))
      have hxy : X₀ + Y₀ = X₁ + Y₁ := Nat.add_right_cancel (eX' ▸ Nat.succ.inj heq)
      have eY : Y₀ = Y₁ := Nat.le_antisymm hY (Nat.le_of_add_le_add_left (a := X₀)
        (by calc X₀ + Y₁ ≤ X₁ + Y₁ := Nat.add_le_add_right hX _
              _ = X₀ + Y₀ := hxy.symm))
      have eX : X₀ = X₁ := Nat.add_right_cancel (eY ▸ hxy)
      subst eX eY eX'
      rw [c2_end_eq_id _ αX, c2_end_eq_id _ αY, c2_end_eq_id _ αX']
      exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl hlt⟩

lemma c2_leftOre_inl {X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C2}
    (f₀ : X₀ ⟶ X'₀) (f₁ : X₁ ⟶ X'₁)
    (αX : X₀ ⟶ X₁) (αY : Y₀ ⟶ Y₁) (αX' : X'₀ ⟶ X'₁)
    (hf : f₀ ≫ αX' = αX ≫ f₁) :
    (⟨f₀.bit, Or.inl (by change _ < (_ : ℕ); omega)⟩ : Y₀ ⟶ X₀ + Y₀ + X'₀ + 1) ≫
      c2_leftOre_map αX αY αX' =
      αY ≫ (⟨f₁.bit, Or.inl (by change _ < (_ : ℕ); omega)⟩ : Y₁ ⟶ X₁ + Y₁ + X'₁ + 1) := by
  apply c2Hom_ext
  have hfb : z2Add f₀.bit αX'.bit = z2Add αX.bit f₁.bit := congrArg C2Hom.bit hf
  change z2Add f₀.bit (z2Add (z2Add αX.bit αY.bit) αX'.bit) = z2Add αY.bit f₁.bit
  revert hfb
  cases f₀.bit <;> cases f₁.bit <;> cases αX.bit <;> cases αY.bit <;> cases αX'.bit <;>
    intro h <;> cases h <;> rfl

lemma c2_leftOre_inr {X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C2}
    (u₀ : X₀ ⟶ Y₀) (u₁ : X₁ ⟶ Y₁)
    (αX : X₀ ⟶ X₁) (αY : Y₀ ⟶ Y₁) (αX' : X'₀ ⟶ X'₁)
    (hu : u₀ ≫ αY = αX ≫ u₁) :
    (⟨u₀.bit, Or.inl (by change _ < (_ : ℕ); omega)⟩ : X'₀ ⟶ X₀ + Y₀ + X'₀ + 1) ≫
      c2_leftOre_map αX αY αX' =
      αX' ≫ (⟨u₁.bit, Or.inl (by change _ < (_ : ℕ); omega)⟩ : X'₁ ⟶ X₁ + Y₁ + X'₁ + 1) := by
  apply c2Hom_ext
  have hub : z2Add u₀.bit αY.bit = z2Add αX.bit u₁.bit := congrArg C2Hom.bit hu
  change z2Add u₀.bit (z2Add (z2Add αX.bit αY.bit) αX'.bit) = z2Add αX'.bit u₁.bit
  revert hub
  cases u₀.bit <;> cases u₁.bit <;> cases αX.bit <;> cases αY.bit <;> cases αX'.bit <;>
    intro h <;> cases h <;> rfl

lemma c2_leftOre_comp {X₀ Y₀ X'₀ X₁ Y₁ X'₁ X₂ Y₂ X'₂ : C2}
    (αX : X₀ ⟶ X₁) (αY : Y₀ ⟶ Y₁) (αX' : X'₀ ⟶ X'₁)
    (βX : X₁ ⟶ X₂) (βY : Y₁ ⟶ Y₂) (βX' : X'₁ ⟶ X'₂) :
    c2_leftOre_map (αX ≫ βX) (αY ≫ βY) (αX' ≫ βX') =
      c2_leftOre_map αX αY αX' ≫ c2_leftOre_map βX βY βX' := by
  apply c2Hom_ext
  change z2Add (z2Add (z2Add αX.bit βX.bit) (z2Add αY.bit βY.bit)) (z2Add αX'.bit βX'.bit) =
    z2Add (z2Add (z2Add αX.bit αY.bit) αX'.bit) (z2Add (z2Add βX.bit βY.bit) βX'.bit)
  cases αX.bit <;> cases αY.bit <;> cases αX'.bit <;>
    cases βX.bit <;> cases βY.bit <;> cases βX'.bit <;> rfl

/-- The one-object finite groupoid `D₂ = B(ℤ/2ℤ)`. -/
inductive D2 : Type
  | star : D2

instance instSmallCategoryD2 : SmallCategory D2 where
  Hom _ _ := Bool
  id _ := false
  comp a b := z2Add a b
  id_comp := false_z2Add
  comp_id := z2Add_false
  assoc := z2Add_assoc

/-- The delooping projection `π₂ : C₂ ⥤ D₂`. -/
def pi2 : C2 ⥤ D2 where
  obj _ := D2.star
  map f := f.bit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The mapping-cylinder category `M₂ = C₂ ⋆ D₂` with objects `Option ℕ` (`some n` for `C₂`,
`none` for the cone point `∞` carrying the full `ℤ/2ℤ` endomorphism group). -/
abbrev M2 : Type := Option ℕ

def m2Valid : M2 → M2 → Bool → Prop
  | some m, some n, b => m < n ∨ (m = n ∧ b = false)
  | some _, none, _ => True
  | none, some _, _ => False
  | none, none, _ => True

structure M2Hom (x y : M2) where
  bit : Bool
  valid : m2Valid x y bit

instance instSmallCategoryM2 : SmallCategory M2 where
  Hom := M2Hom
  id x := ⟨false, by cases x <;> simp [m2Valid]⟩
  comp {x y z} f g :=
    ⟨z2Add f.bit g.bit, by
      have hf := f.valid; have hg := g.valid
      match x, y, z with
      | none, none, none => exact trivial
      | some _, none, none => exact trivial
      | some _, some _, none => exact trivial
      | none, some _, _ => exact False.elim hf
      | _, none, some _ => exact False.elim hg
      | some _, some _, some _ => exact (instSmallCategoryC2.comp ⟨f.bit, hf⟩ ⟨g.bit, hg⟩).valid⟩
  id_comp f := by cases f; simp [false_z2Add]
  comp_id f := by cases f; simp [z2Add_false]
  assoc f g h := by
    change M2Hom.mk (z2Add (z2Add f.bit g.bit) h.bit) _ =
      M2Hom.mk (z2Add f.bit (z2Add g.bit h.bit)) _
    congr 1; exact z2Add_assoc f.bit g.bit h.bit

def inclC2 : C2 ⥤ M2 where
  obj n := some n
  map f := ⟨f.bit, f.valid⟩

def inclD2 : D2 ⥤ M2 where
  obj _ := none
  map b := ⟨b, trivial⟩

def retrM2 : M2 ⥤ D2 where
  obj _ := D2.star
  map f := f.bit

lemma inclC2_comp_retrM2 : inclC2 ⋙ retrM2 = pi2 := rfl
lemma inclD2_comp_retrM2 : inclD2 ⋙ retrM2 = 𝟭 D2 := rfl

def unitM2 : 𝟭 M2 ⟶ retrM2 ⋙ inclD2 where
  app x := ⟨false, by cases x <;> exact trivial⟩
  naturality _ _ f := by
    change M2Hom.mk (z2Add f.bit false) _ = M2Hom.mk (z2Add false f.bit) _
    congr 1; exact (z2Add_false f.bit).trans (false_z2Add f.bit).symm

/-- Isomorphism of categories `(D₂ ⥤ C₂) ≅ C₂`: every functor `D₂ ⥤ C₂` is constant. -/
def evD2 : (D2 ⥤ C2) ⥤ C2 where
  obj F := F.obj D2.star
  map η := η.app D2.star

def constD2 : C2 ⥤ (D2 ⥤ C2) where
  obj n :=
    { obj := fun _ => n
      map := fun _ => 𝟙 n
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.id_comp (𝟙 n)).symm }
  map f :=
    { app := fun _ => f
      naturality := fun _ _ _ => (Category.id_comp f).trans (Category.comp_id f).symm }

lemma constD2_comp_evD2 : constD2 ⋙ evD2 = 𝟭 C2 := rfl

def evD2CompConstD2Iso : evD2 ⋙ constD2 ≅ 𝟭 (D2 ⥤ C2) :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents (fun d => by cases d; exact Iso.refl _) (fun {d₁ d₂} b => by
      cases d₁; cases d₂
      change 𝟙 (F.obj D2.star) ≫ 𝟙 (F.obj D2.star) = 𝟙 (F.obj D2.star) ≫ F.map b
      rw [c2_end_eq_id (F.obj D2.star) (F.map b)]))
    (fun {F G} η => by
      ext d; cases d
      change η.app D2.star ≫ 𝟙 (G.obj D2.star) = 𝟙 (F.obj D2.star) ≫ η.app D2.star
      rw [Category.comp_id, Category.id_comp])

-- strict equality `nerveMap evD2 ≫ nerveMap constD2 = 𝟙 (nerve (D2 ⥤ C2))`
lemma evD2_comp_constD2_obj (F : D2 ⥤ C2) : (evD2 ⋙ constD2).obj F = F := by
  cases F with | mk obj map map_id map_comp =>
  have hobj : (fun _ : D2 => obj D2.star) = obj := funext (fun d => by cases d; rfl)
  refine CategoryTheory.Functor.ext (fun d => by cases d; rfl) (fun d₁ d₂ b => ?_)
  cases d₁; cases d₂
  change 𝟙 (obj D2.star) = eqToHom rfl ≫ map b ≫ eqToHom rfl
  rw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (c2_end_eq_id (obj D2.star) (map b)).symm

lemma evD2_comp_constD2 : evD2 ⋙ constD2 = 𝟭 (D2 ⥤ C2) := by
  refine CategoryTheory.Functor.ext evD2_comp_constD2_obj (fun F G η => ?_)
  ext d; cases d
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  change η.app D2.star = 𝟙 (F.obj D2.star) ≫ η.app D2.star ≫ 𝟙 (G.obj D2.star)
  rw [Category.id_comp, Category.comp_id]

def trivEndD2 : D2 ⥤ D2 where
  obj _ := D2.star
  map _ := false
  map_id _ := rfl
  map_comp _ _ := rfl

lemma not_nonempty_iso_triv_id : ¬ Nonempty (trivEndD2 ≅ 𝟭 D2) := by
  rintro ⟨iso⟩
  have h : z2Add false (iso.hom.app D2.star) = z2Add (iso.hom.app D2.star) true :=
    iso.hom.naturality (X := D2.star) (Y := D2.star) (true : D2.star ⟶ D2.star)
  revert h; cases iso.hom.app D2.star <;> intro h <;> cases h

lemma not_equiv_D2_endD2 (F : D2 ⥤ (D2 ⥤ D2)) : ¬ F.IsEquivalence := by
  intro hF
  have : F.IsEquivalence := hF
  let iso₁ := F.objObjPreimageIso trivEndD2
  let iso₂ := F.objObjPreimageIso (𝟭 D2)
  have hd : F.objPreimage trivEndD2 = F.objPreimage (𝟭 D2) := by
    cases F.objPreimage trivEndD2; cases F.objPreimage (𝟭 D2); rfl
  exact not_nonempty_iso_triv_id ⟨iso₁.symm.trans ((eqToIso (congrArg F.obj hd)).trans iso₂)⟩

end M5

namespace M12

/-! ### Section 1. Simplicial identities, horn builder, and quasi-isomorphisms -/

lemma sset_δ_comp_δ {X : SSet.{0}} {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (x : X _⦋n + 2⦌) :
    X.δ i (X.δ j.succ x) = X.δ j (X.δ i.castSucc x) := by
  change (X.map (SimplexCategory.δ j.succ).op ≫ X.map (SimplexCategory.δ i).op) x =
    (X.map (SimplexCategory.δ i.castSucc).op ≫ X.map (SimplexCategory.δ j).op) x
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, SimplexCategory.δ_comp_δ h]

/-- Concrete-numeral simplicial face identity `δ_i (δ_j x) = δ_{j-1} (δ_i x)` for `i < j`. -/
lemma dd {X : SSet.{0}} {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) (j' : Fin (n + 2))
    (i' : Fin (n + 3)) (hij : i.val ≤ j'.val) (hj : j'.val + 1 = j.val) (hi : i'.val = i.val)
    (x : X _⦋n + 2⦌) :
    X.δ i (X.δ j x) = X.δ j' (X.δ i' x) := by
  have h1 : j = j'.succ := Fin.ext hj.symm
  have h2 : i' = i.castSucc := Fin.ext hi
  rw [h1, h2]
  exact sset_δ_comp_δ (Fin.le_def.mpr hij) x

lemma sset_δ_comp_σ_self {X : SSet.{0}} {n : ℕ} {i : Fin (n + 1)} (x : X _⦋n⦌) :
    X.δ i.castSucc (X.σ i x) = x := by
  change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.δ i.castSucc).op) x = x
  rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, X.map_id]; rfl

lemma sset_δ_comp_σ_succ {X : SSet.{0}} {n : ℕ} {i : Fin (n + 1)} (x : X _⦋n⦌) :
    X.δ i.succ (X.σ i x) = x := by
  change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.δ i.succ).op) x = x
  rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, X.map_id]; rfl

lemma sset_δ_comp_σ_of_le {X : SSet.{0}} {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : i ≤ j.castSucc) (x : X _⦋n + 1⦌) :
    X.δ i.castSucc (X.σ j.succ x) = X.σ j (X.δ i x) := by
  change (X.map (SimplexCategory.σ j.succ).op ≫ X.map (SimplexCategory.δ i.castSucc).op) x =
    (X.map (SimplexCategory.δ i).op ≫ X.map (SimplexCategory.σ j).op) x
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_le h]

lemma sset_δ_comp_σ_of_gt {X : SSet.{0}} {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : j.castSucc < i) (x : X _⦋n + 1⦌) :
    X.δ i.succ (X.σ j.castSucc x) = X.σ j (X.δ i x) := by
  change (X.map (SimplexCategory.σ j.castSucc).op ≫ X.map (SimplexCategory.δ i.succ).op) x =
    (X.map (SimplexCategory.δ i).op ≫ X.map (SimplexCategory.σ j).op) x
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_gt h]

lemma sset_σ_comp_σ {X : SSet.{0}} {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (x : X _⦋n⦌) :
    X.σ j.succ (X.σ i x) = X.σ i.castSucc (X.σ j x) := by
  change (X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.σ j.succ).op) x =
    (X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.σ i.castSucc).op) x
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, SimplexCategory.σ_comp_σ h]

/-- Universal characterization of a morphism `Λ[n + 2, k] ⟶ X` as compatible `(n+1)`-simplices. -/
lemma horn_hom_of_faces {X : SSet.{0}} {n : ℕ} (k : Fin (n + 3))
    (F : ∀ j : Fin (n + 3), j ≠ k → X _⦋n + 1⦌)
    (hcompat : ∀ (i j : Fin (n + 2)), i ≤ j →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        X.δ i (F j.succ hj) = X.δ j (F i.castSucc hi)) :
    ∃ u : (Λ[n + 2, k] : SSet.{0}) ⟶ X,
      ∀ (j : Fin (n + 3)) (hj : j ≠ k),
        u.app (Opposite.op ⦋n + 1⦌) (horn.face k j hj) = F j hj := by
  have hmem : ∀ {m : SimplexCategory} (α : m ⟶ ⦋n + 2⦌),
      stdSimplex.objEquiv.symm α ∈ (Λ[n + 2, k]).obj (Opposite.op m) →
      ∃ j : Fin (n + 3), j ≠ k ∧ ∀ t : Fin (m.len + 1), α.toOrderHom t ≠ j := by
    intro m α hα
    have hnot : ¬ (({k}ᶜ : Set (Fin (n + 3))) ⊆ Set.range α.toOrderHom) := by
      intro hsub
      have hrange : Set.range α.toOrderHom ∪ {k} = Set.univ := by
        ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        by_cases hx : x = k
        · exact Or.inr hx
        · exact Or.inl (hsub hx)
      rw [horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hα
      obtain ⟨⟨j, hj⟩, hjmem⟩ := hα
      obtain ⟨t, ht⟩ := hsub hj
      rw [stdSimplex.mem_face_iff] at hjmem
      have h1 : α.toOrderHom t ≠ j := Finset.mem_singleton.not.mp (Finset.mem_compl.mp (hjmem t))
      exact h1 ht
    rw [Set.not_subset] at hnot
    obtain ⟨j, hj, hnr⟩ := hnot
    exact ⟨j, by simpa using hj, fun t ht => hnr ⟨t, ht⟩⟩
  let pickJ : ∀ {m : SimplexCategory} (α : m ⟶ ⦋n + 2⦌),
      stdSimplex.objEquiv.symm α ∈ (Λ[n + 2, k]).obj (Opposite.op m) →
      { j : Fin (n + 3) // j ≠ k ∧ ∀ t : Fin (m.len + 1), α.toOrderHom t ≠ j } :=
    fun α hα => ⟨Classical.choose (hmem α hα), Classical.choose_spec (hmem α hα)⟩
  let predAbove {r : ℕ} (j x : Fin (r + 2)) (hx : x ≠ j) : Fin (r + 1) :=
    if h : x.val < j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by
      have := x.isLt; have : x.val ≠ j.val := fun e => hx (Fin.ext e); omega⟩
  have hδ_pred : ∀ {r : ℕ} (j x : Fin (r + 2)) (hx : x ≠ j),
      (SimplexCategory.δ j).toOrderHom (predAbove j x hx) = x := by
    intro r j x hx
    have hne : x.val ≠ j.val := fun e => hx (Fin.ext e)
    apply Fin.ext
    change (j.succAbove (predAbove j x hx)).val = x.val
    by_cases h1 : x.val < j.val
    · have hp : (predAbove j x hx).castSucc < j :=
        Fin.lt_def.mpr (by dsimp only [predAbove]; rw [dif_pos h1]; exact h1)
      rw [Fin.succAbove_of_castSucc_lt _ _ hp]
      dsimp only [predAbove]; rw [dif_pos h1]; rfl
    · have hp : j ≤ (predAbove j x hx).castSucc := by
        simp only [predAbove, dif_neg h1, Fin.le_def, Fin.val_castSucc]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hp]
      simp only [predAbove, dif_neg h1, Fin.val_succ]; omega
  let factorMap {r : ℕ} {m : SimplexCategory} (α : m ⟶ ⦋r + 1⦌) (j : Fin (r + 2))
      (hj : ∀ t, α.toOrderHom t ≠ j) : m ⟶ ⦋r⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun t => predAbove j (α.toOrderHom t) (hj t)
        monotone' := fun a b hab => by
          have hle : (α.toOrderHom a).val ≤ (α.toOrderHom b).val := α.toOrderHom.monotone hab
          have ha : (α.toOrderHom a).val ≠ j.val := fun e => hj a (Fin.ext e)
          have hb : (α.toOrderHom b).val ≠ j.val := fun e => hj b (Fin.ext e)
          rw [Fin.le_def]
          dsimp only [predAbove]
          split_ifs <;> dsimp <;> omega }
  have hfactor_comp : ∀ {r : ℕ} {m : SimplexCategory} (α : m ⟶ ⦋r + 1⦌) (j : Fin (r + 2))
      (hj : ∀ t, α.toOrderHom t ≠ j),
      factorMap α j hj ≫ SimplexCategory.δ j = α := by
    intro r m α j hj
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
    exact hδ_pred j (α.toOrderHom t) (hj t)
  have hindep : ∀ {m : SimplexCategory} (α : m ⟶ ⦋n + 2⦌)
      (j₁ j₂ : Fin (n + 3)) (hk₁ : j₁ ≠ k) (hk₂ : j₂ ≠ k)
      (h₁ : ∀ t, α.toOrderHom t ≠ j₁) (h₂ : ∀ t, α.toOrderHom t ≠ j₂),
      X.map (factorMap α j₁ h₁).op (F j₁ hk₁) =
        X.map (factorMap α j₂ h₂).op (F j₂ hk₂) := by
    suffices hlt : ∀ {m : SimplexCategory} (α : m ⟶ ⦋n + 2⦌)
        (i' j' : Fin (n + 2)) (hij : i' ≤ j')
        (hk₁ : i'.castSucc ≠ k) (hk₂ : j'.succ ≠ k)
        (h₁ : ∀ t, α.toOrderHom t ≠ i'.castSucc) (h₂ : ∀ t, α.toOrderHom t ≠ j'.succ),
        X.map (factorMap α i'.castSucc h₁).op (F i'.castSucc hk₁) =
          X.map (factorMap α j'.succ h₂).op (F j'.succ hk₂) by
      intro m α j₁ j₂ hk₁ hk₂ h₁ h₂
      rcases lt_trichotomy j₁ j₂ with h | rfl | h
      · have hltv : j₁.val < j₂.val := h
        let i' : Fin (n + 2) := ⟨j₁.val, by have := j₂.isLt; omega⟩
        let j' : Fin (n + 2) := ⟨j₂.val - 1, by have := j₂.isLt; omega⟩
        have hi : j₁ = i'.castSucc := Fin.ext rfl
        have hj : j₂ = j'.succ := Fin.ext (by dsimp [j']; omega)
        revert hk₁ hk₂ h₁ h₂; rw [hi, hj]
        exact fun hk₁ hk₂ h₁ h₂ =>
          hlt α i' j' (Fin.le_def.mpr (by dsimp [i', j']; omega)) hk₁ hk₂ h₁ h₂
      · rfl
      · have hltv : j₂.val < j₁.val := h
        let i' : Fin (n + 2) := ⟨j₂.val, by have := j₁.isLt; omega⟩
        let j' : Fin (n + 2) := ⟨j₁.val - 1, by have := j₁.isLt; omega⟩
        have hi : j₂ = i'.castSucc := Fin.ext rfl
        have hj : j₁ = j'.succ := Fin.ext (by dsimp [j']; omega)
        revert hk₁ hk₂ h₁ h₂; rw [hi, hj]
        exact fun hk₁ hk₂ h₁ h₂ =>
          (hlt α i' j' (Fin.le_def.mpr (by dsimp [i', j']; omega)) hk₂ hk₁ h₂ h₁).symm
    intro m α i' j' hij hk₁ hk₂ h₁ h₂
    have hβ₁ : ∀ t, (factorMap α j'.succ h₂).toOrderHom t ≠ i' := by
      intro t ht
      have heq : (SimplexCategory.δ j'.succ).toOrderHom
          (predAbove j'.succ (α.toOrderHom t) (h₂ t)) =
          (SimplexCategory.δ j'.succ).toOrderHom i' :=
        congrArg (SimplexCategory.δ j'.succ).toOrderHom ht
      rw [hδ_pred j'.succ (α.toOrderHom t) (h₂ t)] at heq
      have hval : (SimplexCategory.δ j'.succ).toOrderHom i' = i'.castSucc :=
        Fin.succAbove_of_castSucc_lt j'.succ i'
          (Fin.lt_def.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hij)))
      exact h₁ t (heq.trans hval)
    let γ : m ⟶ ⦋n⦌ := factorMap (factorMap α j'.succ h₂) i' hβ₁
    have hγ₂ : γ ≫ SimplexCategory.δ i' = factorMap α j'.succ h₂ :=
      hfactor_comp (factorMap α j'.succ h₂) i' hβ₁
    have hγ₁ : γ ≫ SimplexCategory.δ j' = factorMap α i'.castSucc h₁ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
      apply Fin.succAbove_right_injective (p := i'.castSucc)
      have heq : γ ≫ SimplexCategory.δ j' ≫ SimplexCategory.δ i'.castSucc =
          factorMap α i'.castSucc h₁ ≫ SimplexCategory.δ i'.castSucc := by
        rw [← SimplexCategory.δ_comp_δ hij, ← Category.assoc, hγ₂,
          hfactor_comp α j'.succ h₂, hfactor_comp α i'.castSucc h₁]
      exact congrArg (fun (q : m ⟶ ⦋n + 2⦌) => q.toOrderHom t) heq
    calc X.map (factorMap α i'.castSucc h₁).op (F i'.castSucc hk₁)
        = X.map γ.op (X.δ j' (F i'.castSucc hk₁)) := by
          rw [← hγ₁, op_comp, X.map_comp]; rfl
      _ = X.map γ.op (X.δ i' (F j'.succ hk₂)) := by rw [hcompat i' j' hij hk₁ hk₂]
      _ = X.map (factorMap α j'.succ h₂).op (F j'.succ hk₂) := by
          rw [← hγ₂, op_comp, X.map_comp]; rfl
  have hmem' : ∀ {m : SimplexCategoryᵒᵖ} (s : (Λ[n + 2, k] : SSet.{0}).obj m),
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv s.1) ∈
        (Λ[n + 2, k]).obj (Opposite.op m.unop) := fun s => by
    rw [Equiv.symm_apply_apply]; exact s.2
  refine ⟨{
    app := fun m => TypeCat.ofHom (fun s =>
      let p := pickJ (stdSimplex.objEquiv s.1) (hmem' s)
      X.map (factorMap (stdSimplex.objEquiv s.1) p.1 p.2.2).op (F p.1 p.2.1))
    naturality := fun {m₁ m₂} θ => by
      ext s
      let α₁ : m₁.unop ⟶ ⦋n + 2⦌ := stdSimplex.objEquiv s.1
      let p₁ := pickJ α₁ (hmem' s)
      let s₂ : (Λ[n + 2, k] : SSet.{0}).obj m₂ := (Λ[n + 2, k] : SSet.{0}).map θ s
      let α₂ : m₂.unop ⟶ ⦋n + 2⦌ := stdSimplex.objEquiv s₂.1
      let p₂ := pickJ α₂ (hmem' s₂)
      have hα₂ : α₂ = θ.unop ≫ α₁ := rfl
      have hp₁' : ∀ t, α₂.toOrderHom t ≠ p₁.1 := fun t => p₁.2.2 (θ.unop.toOrderHom t)
      have hfac : factorMap α₂ p₁.1 hp₁' = θ.unop ≫ factorMap α₁ p₁.1 p₁.2.2 := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
        apply Fin.succAbove_right_injective (p := p₁.1)
        exact congrArg (fun q => q.toOrderHom t)
          ((hfactor_comp α₂ p₁.1 hp₁').trans
            (hα₂.trans (congrArg (θ.unop ≫ ·) (hfactor_comp α₁ p₁.1 p₁.2.2).symm)))
      change X.map (factorMap α₂ p₂.1 p₂.2.2).op (F p₂.1 p₂.2.1) =
        X.map θ (X.map (factorMap α₁ p₁.1 p₁.2.2).op (F p₁.1 p₁.2.1))
      rw [hindep α₂ p₂.1 p₁.1 p₂.2.1 p₁.2.1 p₂.2.2 hp₁', hfac, op_comp, X.map_comp]; rfl
  }, fun j hj => ?_⟩
  let s := horn.face k j hj
  let α : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ := stdSimplex.objEquiv s.1
  let p := pickJ α (hmem' s)
  have hα : α = SimplexCategory.δ j := Equiv.apply_symm_apply stdSimplex.objEquiv _
  have hj' : ∀ t, α.toOrderHom t ≠ j := fun t => by rw [hα]; exact Fin.succAbove_ne j t
  have hfid : factorMap α j hj' = 𝟙 ⦋n + 1⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
    apply Fin.succAbove_right_injective (p := j)
    exact congrArg (fun q => q.toOrderHom t) ((hfactor_comp α j hj').trans hα)
  change X.map (factorMap α p.1 p.2.2).op (F p.1 p.2.1) = F j hj
  rw [hindep α p.1 j p.2.1 hj p.2.2 hj', hfid, op_id, X.map_id]; rfl

lemma horn_fill_faces {X : SSet.{0}} [Quasicategory X] {n : ℕ} (k : Fin (n + 3))
    (h0 : 0 < k) (hk : k < Fin.last (n + 2))
    (F : ∀ j : Fin (n + 3), j ≠ k → X _⦋n + 1⦌)
    (hcompat : ∀ (i j : Fin (n + 2)), i ≤ j →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        X.δ i (F j.succ hj) = X.δ j (F i.castSucc hi)) :
    ∃ w : X _⦋n + 2⦌, ∀ (j : Fin (n + 3)) (hj : j ≠ k), X.δ j w = F j hj := by
  obtain ⟨u, hu⟩ := horn_hom_of_faces k F hcompat
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hk u
  refine ⟨SSet.yonedaEquiv σ, fun j hj => ?_⟩
  rw [← hu j hj, hσ]
  exact (NatTrans.naturality_apply σ (SimplexCategory.δ j).op
    (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))).symm

def IsQuasiIso {Q : SSet.{0}} (f : Q _⦋1⦌) : Prop :=
  ∃ (g : Q _⦋1⦌) (α β : Q _⦋2⦌),
    Q.δ 2 α = f ∧ Q.δ 0 α = g ∧ Q.δ 1 α = Q.σ 0 (Q.δ 1 f) ∧
    Q.δ 2 β = g ∧ Q.δ 0 β = f ∧ Q.δ 1 β = Q.σ 0 (Q.δ 0 f)

/-! ### Section 2. Right fibrations and Joyal's special left horn theorem -/

/-- A morphism `p : X ⟶ Y` is a right fibration if it has the right lifting property against
all right and inner horns `Λ[n + 1, k] ↪ Δ[n + 1]` (`0 < k ≤ n + 1`, `n ≥ 0`). -/
def IsRightFibration {X Y : SSet.{0}} (p : X ⟶ Y) : Prop :=
  (∀ (x : X _⦋0⦌) (v : Y _⦋1⦌), p.app (Opposite.op ⦋0⦌) x = Y.δ 0 v →
    ∃ w : X _⦋1⦌, p.app (Opposite.op ⦋1⦌) w = v ∧ X.δ 0 w = x) ∧
  (∀ {n : ℕ} (k : Fin (n + 3)), 0 < k.val →
    ∀ (F : ∀ j : Fin (n + 3), j ≠ k → X _⦋n + 1⦌),
      (∀ (i j : Fin (n + 2)), i ≤ j →
        ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
          X.δ i (F j.succ hj) = X.δ j (F i.castSucc hi)) →
      ∀ (v : Y _⦋n + 2⦌),
        (∀ (j : Fin (n + 3)) (hj : j ≠ k), p.app (Opposite.op ⦋n + 1⦌) (F j hj) = Y.δ j v) →
        ∃ w : X _⦋n + 2⦌,
          p.app (Opposite.op ⦋n + 2⦌) w = v ∧
          ∀ (j : Fin (n + 3)) (hj : j ≠ k), X.δ j w = F j hj)

lemma p_δ {X Y : SSet.{0}} (p : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    p.app (Opposite.op ⦋n⦌) (X.δ i x) = Y.δ i (p.app (Opposite.op ⦋n + 1⦌) x) :=
  NatTrans.naturality_apply p (SimplexCategory.δ i).op x

lemma p_σ {X Y : SSet.{0}} (p : X ⟶ Y) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    p.app (Opposite.op ⦋n + 1⦌) (X.σ i x) = Y.σ i (p.app (Opposite.op ⦋n⦌) x) :=
  NatTrans.naturality_apply p (SimplexCategory.σ i).op x

lemma fill2_1 {Y : SSet.{0}} [Quasicategory Y] (f0 f2 : Y _⦋1⦌) (h02 : Y.δ 0 f2 = Y.δ 1 f0) :
    ∃ w : Y _⦋2⦌, Y.δ 0 w = f0 ∧ Y.δ 2 w = f2 := by
  let F : ∀ j : Fin 3, j ≠ 1 → Y _⦋1⦌
    | 0, _ => f0 | 2, _ => f2 | 1, h => absurd rfl h
  obtain ⟨w, hw⟩ := horn_fill_faces (X := Y) (1 : Fin 3) (by simp [Fin.lt_def])
    (by simp [Fin.lt_def, Fin.last]) F (by
      intro i j hij hi hj; fin_cases i <;> fin_cases j
      all_goals first | exact absurd rfl hi | exact absurd rfl hj | exact h02 | exact h02.symm)
  exact ⟨w, hw 0 (by simp), hw 2 (by simp)⟩

lemma fill3_1 {Y : SSet.{0}} [Quasicategory Y] (f0 f2 f3 : Y _⦋2⦌)
    (h02 : Y.δ 0 f2 = Y.δ 1 f0) (h03 : Y.δ 0 f3 = Y.δ 2 f0) (h23 : Y.δ 2 f3 = Y.δ 2 f2) :
    ∃ w : Y _⦋3⦌, Y.δ 0 w = f0 ∧ Y.δ 2 w = f2 ∧ Y.δ 3 w = f3 := by
  let F : ∀ j : Fin 4, j ≠ 1 → Y _⦋2⦌
    | 0, _ => f0 | 2, _ => f2 | 3, _ => f3 | 1, h => absurd rfl h
  obtain ⟨w, hw⟩ := horn_fill_faces (X := Y) (1 : Fin 4) (by simp [Fin.lt_def])
    (by simp [Fin.lt_def, Fin.last]) F (by
      intro i j hij hi hj; fin_cases i <;> fin_cases j
      all_goals first | exact absurd rfl hi | exact absurd rfl hj
                      | exact h02 | exact h03 | exact h23
                      | exact absurd hij (by simp))
  exact ⟨w, hw 0 (by simp), hw 2 (by simp), hw 3 (by simp)⟩

lemma fill3_2 {Y : SSet.{0}} [Quasicategory Y] (f0 f1 f3 : Y _⦋2⦌)
    (h01 : Y.δ 0 f1 = Y.δ 0 f0) (h03 : Y.δ 0 f3 = Y.δ 2 f0) (h13 : Y.δ 1 f3 = Y.δ 2 f1) :
    ∃ w : Y _⦋3⦌, Y.δ 0 w = f0 ∧ Y.δ 1 w = f1 ∧ Y.δ 3 w = f3 := by
  let F : ∀ j : Fin 4, j ≠ 2 → Y _⦋2⦌
    | 0, _ => f0 | 1, _ => f1 | 3, _ => f3 | 2, h => absurd rfl h
  obtain ⟨w, hw⟩ := horn_fill_faces (X := Y) (2 : Fin 4) (by simp [Fin.lt_def])
    (by simp [Fin.lt_def, Fin.last]) F (by
      intro i j hij hi hj; fin_cases i <;> fin_cases j
      all_goals first | exact absurd rfl hi | exact absurd rfl hj
                      | exact h01 | exact h03 | exact h13
                      | exact absurd hij (by simp))
  exact ⟨w, hw 0 (by simp), hw 1 (by simp), hw 3 (by simp)⟩

lemma lift2_1 {X Y : SSet.{0}} {p : X ⟶ Y} (hp : IsRightFibration p)
    (f0 f2 : X _⦋1⦌) (v : Y _⦋2⦌) (h02 : X.δ 0 f2 = X.δ 1 f0)
    (hp0 : p.app _ f0 = Y.δ 0 v) (hp2 : p.app _ f2 = Y.δ 2 v) :
    ∃ w : X _⦋2⦌, p.app _ w = v ∧ X.δ 0 w = f0 ∧ X.δ 2 w = f2 := by
  let F : ∀ j : Fin 3, j ≠ 1 → X _⦋1⦌
    | 0, _ => f0 | 2, _ => f2 | 1, h => absurd rfl h
  obtain ⟨w, hpw, hw⟩ := hp.2 (1 : Fin 3) (by simp) F (by
    intro i j _ hi hj; fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hi | exact absurd rfl hj | exact h02) v (by
    intro j hj; fin_cases j
    all_goals first | exact absurd rfl hj | exact hp0 | exact hp2)
  exact ⟨w, hpw, hw 0 (by simp), hw 2 (by simp)⟩

lemma lift2_2 {X Y : SSet.{0}} {p : X ⟶ Y} (hp : IsRightFibration p)
    (f0 f1 : X _⦋1⦌) (v : Y _⦋2⦌) (h01 : X.δ 0 f1 = X.δ 0 f0)
    (hp0 : p.app _ f0 = Y.δ 0 v) (hp1 : p.app _ f1 = Y.δ 1 v) :
    ∃ w : X _⦋2⦌, p.app _ w = v ∧ X.δ 0 w = f0 ∧ X.δ 1 w = f1 := by
  let F : ∀ j : Fin 3, j ≠ 2 → X _⦋1⦌
    | 0, _ => f0 | 1, _ => f1 | 2, h => absurd rfl h
  obtain ⟨w, hpw, hw⟩ := hp.2 (2 : Fin 3) (by simp) F (by
    intro i j hij hi hj; fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hi | exact absurd rfl hj | exact h01
                    | exact absurd hij (by simp)) v (by
    intro j hj; fin_cases j
    all_goals first | exact absurd rfl hj | exact hp0 | exact hp1)
  exact ⟨w, hpw, hw 0 (by simp), hw 1 (by simp)⟩

lemma lift3_1 {X Y : SSet.{0}} {p : X ⟶ Y} (hp : IsRightFibration p)
    (f0 f2 f3 : X _⦋2⦌) (v : Y _⦋3⦌)
    (h02 : X.δ 0 f2 = X.δ 1 f0) (h03 : X.δ 0 f3 = X.δ 2 f0) (h23 : X.δ 2 f3 = X.δ 2 f2)
    (hp0 : p.app _ f0 = Y.δ 0 v) (hp2 : p.app _ f2 = Y.δ 2 v) (hp3 : p.app _ f3 = Y.δ 3 v) :
    ∃ w : X _⦋3⦌, p.app _ w = v ∧ X.δ 0 w = f0 ∧ X.δ 2 w = f2 ∧ X.δ 3 w = f3 := by
  let F : ∀ j : Fin 4, j ≠ 1 → X _⦋2⦌
    | 0, _ => f0 | 2, _ => f2 | 3, _ => f3 | 1, h => absurd rfl h
  obtain ⟨w, hpw, hw⟩ := hp.2 (1 : Fin 4) (by simp) F (by
    intro i j hij hi hj; fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hi | exact absurd rfl hj
                    | exact h02 | exact h03 | exact h23
                    | exact absurd hij (by simp)) v (by
    intro j hj; fin_cases j
    all_goals first | exact absurd rfl hj | exact hp0 | exact hp2 | exact hp3)
  exact ⟨w, hpw, hw 0 (by simp), hw 2 (by simp), hw 3 (by simp)⟩

lemma lift3_2 {X Y : SSet.{0}} {p : X ⟶ Y} (hp : IsRightFibration p)
    (f0 f1 f3 : X _⦋2⦌) (v : Y _⦋3⦌)
    (h01 : X.δ 0 f1 = X.δ 0 f0) (h03 : X.δ 0 f3 = X.δ 2 f0) (h13 : X.δ 1 f3 = X.δ 2 f1)
    (hp0 : p.app _ f0 = Y.δ 0 v) (hp1 : p.app _ f1 = Y.δ 1 v) (hp3 : p.app _ f3 = Y.δ 3 v) :
    ∃ w : X _⦋3⦌, p.app _ w = v ∧ X.δ 0 w = f0 ∧ X.δ 1 w = f1 ∧ X.δ 3 w = f3 := by
  let F : ∀ j : Fin 4, j ≠ 2 → X _⦋2⦌
    | 0, _ => f0 | 1, _ => f1 | 3, _ => f3 | 2, h => absurd rfl h
  obtain ⟨w, hpw, hw⟩ := hp.2 (2 : Fin 4) (by simp) F (by
    intro i j hij hi hj; fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hi | exact absurd rfl hj
                    | exact h01 | exact h03 | exact h13
                    | exact absurd hij (by simp)) v (by
    intro j hj; fin_cases j
    all_goals first | exact absurd rfl hj | exact hp0 | exact hp1 | exact hp3)
  exact ⟨w, hpw, hw 0 (by simp), hw 1 (by simp), hw 3 (by simp)⟩

lemma lift3_3 {X Y : SSet.{0}} {p : X ⟶ Y} (hp : IsRightFibration p)
    (f0 f1 f2 : X _⦋2⦌) (v : Y _⦋3⦌)
    (h01 : X.δ 0 f1 = X.δ 0 f0) (h02 : X.δ 0 f2 = X.δ 1 f0) (h12 : X.δ 1 f2 = X.δ 1 f1)
    (hp0 : p.app _ f0 = Y.δ 0 v) (hp1 : p.app _ f1 = Y.δ 1 v) (hp2 : p.app _ f2 = Y.δ 2 v) :
    ∃ w : X _⦋3⦌, p.app _ w = v ∧ X.δ 0 w = f0 ∧ X.δ 1 w = f1 ∧ X.δ 2 w = f2 := by
  let F : ∀ j : Fin 4, j ≠ 3 → X _⦋2⦌
    | 0, _ => f0 | 1, _ => f1 | 2, _ => f2 | 3, h => absurd rfl h
  obtain ⟨w, hpw, hw⟩ := hp.2 (3 : Fin 4) (by simp) F (by
    intro i j hij hi hj; fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hi | exact absurd rfl hj
                    | exact h01 | exact h02 | exact h12
                    | exact absurd hij (by simp)) v (by
    intro j hj; fin_cases j
    all_goals first | exact absurd rfl hj | exact hp0 | exact hp1 | exact hp2)
  exact ⟨w, hpw, hw 0 (by simp), hw 1 (by simp), hw 2 (by simp)⟩

lemma d0_s00 {Z : SSet.{0}} (z : Z _⦋0⦌) : Z.δ 0 (Z.σ 0 z) = z :=
  sset_δ_comp_σ_self (i := 0) z
lemma d1_s00 {Z : SSet.{0}} (z : Z _⦋0⦌) : Z.δ 1 (Z.σ 0 z) = z :=
  sset_δ_comp_σ_succ (i := 0) z
lemma d0_s01 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 0 (Z.σ 0 z) = z :=
  sset_δ_comp_σ_self (i := 0) z
lemma d1_s01 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 1 (Z.σ 0 z) = z :=
  sset_δ_comp_σ_succ (i := 0) z
lemma d2_s01 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 2 (Z.σ 0 z) = Z.σ 0 (Z.δ 1 z) :=
  sset_δ_comp_σ_of_gt (i := 1) (j := 0) (by simp [Fin.lt_def]) z
lemma d0_s11 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 0 (Z.σ 1 z) = Z.σ 0 (Z.δ 0 z) :=
  sset_δ_comp_σ_of_le (i := 0) (j := 0) (le_refl 0) z
lemma d1_s11 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 1 (Z.σ 1 z) = z :=
  sset_δ_comp_σ_self (i := 1) z
lemma d2_s11 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 2 (Z.σ 1 z) = z :=
  sset_δ_comp_σ_succ (i := 1) z

/-- Base case `n = 2` of Joyal's special left horn lifting for right fibrations. -/
lemma rightFib_special_left_two {X Y : SSet.{0}} [Quasicategory Y] {p : X ⟶ Y}
    (hp : IsRightFibration p) (uc uf : X _⦋1⦌) (hucf : X.δ 1 uf = X.δ 1 uc)
    (hiso : IsQuasiIso uf) (v : Y _⦋2⦌)
    (hpc : p.app _ uc = Y.δ 1 v) (hpf : p.app _ uf = Y.δ 2 v) :
    ∃ w : X _⦋2⦌, p.app _ w = v ∧ X.δ 1 w = uc ∧ X.δ 2 w = uf := by
  obtain ⟨ug, uα, uβ, huα2, huα0, huα1, huβ2, huβ0, huβ1⟩ := hiso
  set ux0 : X _⦋0⦌ := X.δ 1 uf
  set x0 : Y _⦋0⦌ := p.app _ ux0
  set f : Y _⦋1⦌ := p.app _ uf
  set g : Y _⦋1⦌ := p.app _ ug
  set c : Y _⦋1⦌ := p.app _ uc
  set b : Y _⦋1⦌ := Y.δ 0 v
  set α : Y _⦋2⦌ := p.app _ uα
  set β : Y _⦋2⦌ := p.app _ uβ
  have hug0 : X.δ 0 ug = ux0 := by
    have h := dd (X := X) 0 1 0 0 (by simp) rfl rfl uα
    rw [huα0, huα1, d0_s00] at h; exact h.symm
  have hβ0 : Y.δ 0 β = f := by rw [← p_δ p, huβ0]
  have hβ1 : Y.δ 1 β = Y.σ 0 (Y.δ 0 f) := by rw [← p_δ p, huβ1, p_σ p, p_δ p]
  have hβ2 : Y.δ 2 β = g := by rw [← p_δ p, huβ2]
  have hα0 : Y.δ 0 α = g := by rw [← p_δ p, huα0]
  have hα1 : Y.δ 1 α = Y.σ 0 x0 := by rw [← p_δ p, huα1, p_σ p]
  have hα2 : Y.δ 2 α = f := by rw [← p_δ p, huα2]
  have hdb1 : Y.δ 1 b = Y.δ 0 f := by
    have h := dd (X := Y) 0 2 1 0 (by simp) rfl rfl v
    rw [← hpf] at h; exact h.symm
  obtain ⟨U, hU0, hU1, hU3⟩ := fill3_2 v (Y.σ 0 b) β
    (d0_s01 b) (hβ0.trans hpf) (by rw [hβ1, d2_s01, hdb1])
  have hd2U_0 : Y.δ 0 (Y.δ 2 U) = c := by
    rw [dd (X := _) 0 2 1 0 (by simp) rfl rfl U, hU0, ← hpc]
  have hd2U_1 : Y.δ 1 (Y.δ 2 U) = b := by
    rw [dd (X := _) 1 2 1 1 (by simp) rfl rfl U, hU1, d1_s01]
  have hd2U_2 : Y.δ 2 (Y.δ 2 U) = g := by
    rw [← dd (X := _) 2 3 2 2 (by simp) rfl rfl U, hU3, hβ2]
  obtain ⟨D, hD0, hD2, hD3⟩ := fill3_1 (Y.δ 2 U) v α
    hd2U_1.symm (by rw [hα0, hd2U_2]) (by rw [hα2, ← hpf])
  have hd1D_0 : Y.δ 0 (Y.δ 1 D) = c := by
    rw [dd (X := _) 0 1 0 0 (by simp) rfl rfl D, hD0, hd2U_0]
  have hd1D_1 : Y.δ 1 (Y.δ 1 D) = c := by
    rw [← dd (X := Y) 1 2 1 1 (by simp) rfl rfl D, hD2, hpc]
  have hd1D_2 : Y.δ 2 (Y.δ 1 D) = Y.σ 0 x0 := by
    rw [← dd (X := _) 1 3 2 1 (by simp) rfl rfl D, hD3, hα1]
  obtain ⟨L1b, hpL1b, hL1b0, hL1b1⟩ := lift2_2 hp uc uc (Y.δ 1 D) rfl hd1D_0.symm hd1D_1.symm
  set e : X _⦋1⦌ := X.δ 2 L1b
  have he0 : X.δ 0 e = ux0 := by
    rw [dd (X := _) 0 2 1 0 (by simp) rfl rfl L1b, hL1b0, ← hucf]
  have he1 : X.δ 1 e = ux0 := by
    rw [dd (X := _) 1 2 1 1 (by simp) rfl rfl L1b, hL1b1, ← hucf]
  have hpe : p.app _ e = Y.σ 0 x0 := by rw [p_δ p, hpL1b, hd1D_2]
  obtain ⟨E1, hpE1, hE10, hE11⟩ := lift2_2 hp e (X.σ 0 ux0) (Y.σ 0 (Y.σ 0 x0))
    (by rw [d0_s00, he0]) (by rw [hpe, d0_s01]) (by rw [p_σ p, d1_s01])
  set ei : X _⦋1⦌ := X.δ 2 E1
  have hei0 : X.δ 0 ei = ux0 := by rw [dd (X := _) 0 2 1 0 (by simp) rfl rfl E1, hE10, he1]
  have hei1 : X.δ 1 ei = ux0 := by rw [dd (X := _) 1 2 1 1 (by simp) rfl rfl E1, hE11, d1_s00]
  have hpei : p.app _ ei = Y.σ 0 x0 := by rw [p_δ p, hpE1, d2_s01, d1_s00]
  obtain ⟨E2, hpE2, hE20, hE21⟩ := lift2_2 hp ei (X.σ 0 ux0) (Y.σ 0 (Y.σ 0 x0))
    (by rw [d0_s00, hei0]) (by rw [hpei, d0_s01]) (by rw [p_σ p, d1_s01])
  have hdeg3 : ∀ j : Fin 4, Y.δ j (Y.σ 0 (Y.σ 0 (Y.σ 0 x0))) = Y.σ 0 (Y.σ 0 x0) := by
    intro j; fin_cases j
    · exact sset_δ_comp_σ_self (i := 0) _
    · exact sset_δ_comp_σ_succ (i := 0) _
    · exact (sset_δ_comp_σ_of_gt (i := 1) (j := 0) (by simp [Fin.lt_def]) _).trans
        (congrArg (Y.σ 0) (d1_s01 _))
    · exact (sset_δ_comp_σ_of_gt (i := 2) (j := 0) (by simp [Fin.lt_def]) _).trans
        (congrArg (Y.σ 0) ((d2_s01 _).trans (congrArg (Y.σ 0) (d1_s00 _))))
  obtain ⟨E3, hpE3, hE30, hE31, hE33⟩ := lift3_2 hp E1 (X.σ 0 e) E2
    (Y.σ 0 (Y.σ 0 (Y.σ 0 x0)))
    (by rw [d0_s01, hE10]) hE20 (by rw [hE21, d2_s01, he1])
    (by rw [hpE1, hdeg3]) (by rw [p_σ p, hpe, hdeg3]) (by rw [hpE2, hdeg3])
  have hd2E3_0 : X.δ 0 (X.δ 2 E3) = X.σ 0 ux0 := by
    rw [dd (X := _) 0 2 1 0 (by simp) rfl rfl E3, hE30, hE11]
  have hd2E3_1 : X.δ 1 (X.δ 2 E3) = e := by
    rw [dd (X := _) 1 2 1 1 (by simp) rfl rfl E3, hE31, d1_s01]
  have hd2E3_2 : X.δ 2 (X.δ 2 E3) = X.δ 2 E2 := by
    rw [← dd (X := _) 2 3 2 2 (by simp) rfl rfl E3, hE33]
  obtain ⟨E8, hpE8, hE80, hE82, hE83⟩ := lift3_1 hp (X.σ 0 ei) E2 (X.δ 2 E3)
    (Y.σ 0 (Y.σ 0 (Y.σ 0 x0)))
    (by rw [hE20, d1_s01]) (by rw [hd2E3_0, d2_s01, hei1]) hd2E3_2
    (by rw [p_σ p, hpei, hdeg3]) (by rw [hpE2, hdeg3]) (by rw [p_δ p, hpE3, hdeg3, hdeg3])
  have hd1E8_0 : X.δ 0 (X.δ 1 E8) = ei := by
    rw [dd (X := _) 0 1 0 0 (by simp) rfl rfl E8, hE80, d0_s01]
  have hd1E8_1 : X.δ 1 (X.δ 1 E8) = X.σ 0 ux0 := by
    rw [← dd (X := _) 1 2 1 1 (by simp) rfl rfl E8, hE82, hE21]
  have hd1E8_2 : X.δ 2 (X.δ 1 E8) = e := by
    rw [← dd (X := _) 1 3 2 1 (by simp) rfl rfl E8, hE83, hd2E3_1]
  have hdg0 : Y.δ 0 g = x0 := by rw [← p_δ p, hug0]
  obtain ⟨G1, hpG1, hG10, hG11⟩ := lift2_2 hp ei ug (Y.σ 1 g)
    (by rw [hug0, hei0]) (by rw [hpei, d0_s11, hdg0]) (by rw [d1_s11])
  obtain ⟨SA, hpSA, hSA0, hSA1, hSA2⟩ := lift3_3 hp G1 (X.δ 1 E8) uα (Y.σ 2 α)
    (by rw [hd1E8_0, hG10]) (by rw [huα0, hG11]) (by rw [huα1, hd1E8_1])
    (by rw [hpG1]
        exact ((sset_δ_comp_σ_of_le (i := 0) (j := 1) (by simp) α).trans
          (congrArg (Y.σ 1) hα0)).symm)
    (by rw [p_δ p, hpE8, hdeg3 1]
        exact ((sset_δ_comp_σ_of_le (i := 1) (j := 1) (le_refl 1) α).trans
          ((congrArg (Y.σ 1) hα1).trans
            (sset_σ_comp_σ (i := 0) (j := 0) (le_refl 0) x0))).symm)
    (sset_δ_comp_σ_self (i := 2) α).symm
  have hd3SA_0 : X.δ 0 (X.δ 3 SA) = X.δ 2 G1 := by
    rw [dd (X := _) 0 3 2 0 (by simp) rfl rfl SA, hSA0]
  have hd3SA_1 : X.δ 1 (X.δ 3 SA) = e := by
    rw [dd (X := _) 1 3 2 1 (by simp) rfl rfl SA, hSA1, hd1E8_2]
  have hd3SA_2 : X.δ 2 (X.δ 3 SA) = uf := by
    rw [dd (X := _) 2 3 2 2 (by simp) rfl rfl SA, hSA2, huα2]
  have hpd3SA : p.app _ (X.δ 3 SA) = α := by
    rw [p_δ p, hpSA]; exact sset_δ_comp_σ_succ (i := 2) α
  have hd2G1_0 : X.δ 0 (X.δ 2 G1) = ux0 := by
    rw [dd (X := _) 0 2 1 0 (by simp) rfl rfl G1, hG10, hei1]
  obtain ⟨Lgc, hpLgc, hLgc0, hLgc2⟩ := lift2_1 hp uc (X.δ 2 G1) (Y.δ 2 U)
    (by rw [hd2G1_0, hucf]) hd2U_0.symm (by rw [p_δ p, hpG1, d2_s11, hd2U_2])
  obtain ⟨LD, hpLD, _, hLD1, hLD3⟩ := lift3_2 hp Lgc L1b (X.δ 3 SA) D
    (by rw [hL1b0, hLgc0]) (by rw [hd3SA_0, hLgc2]) hd3SA_1
    (by rw [hpLgc, hD0]) hpL1b (by rw [hpd3SA, hD3])
  refine ⟨X.δ 2 LD, ?_, ?_, ?_⟩
  · rw [p_δ p, hpLD, hD2]
  · rw [dd (X := _) 1 2 1 1 (by simp) rfl rfl LD, hLD1, hL1b1]
  · rw [← dd (X := _) 2 3 2 2 (by simp) rfl rfl LD, hLD3, hd3SA_2]

/-! ### Over-simplicial set (right slice) and Joyal's special left horn theorem for all `n >= 2` -/

abbrev coneRightObj (m : SimplexCategory) : SimplexCategory := ⦋m.len + 1⦌

def coneRightMap {m₁ m₂ : SimplexCategory} (α : m₁ ⟶ m₂) :
    coneRightObj m₁ ⟶ coneRightObj m₂ :=
  SimplexCategory.Hom.mk
    { toFun := fun i =>
        if h : i.val < m₁.len + 1 then (α.toOrderHom ⟨i.val, h⟩).castSucc
        else Fin.last (m₂.len + 1)
      monotone' := fun a b hab => by
        rw [Fin.le_def]
        by_cases ha : a.val < m₁.len + 1
        · by_cases hb : b.val < m₁.len + 1
          · dsimp only; rw [dif_pos ha, dif_pos hb]
            exact Fin.le_def.mp (α.toOrderHom.monotone (Fin.le_def.mpr hab))
          · dsimp only; rw [dif_pos ha, dif_neg hb]
            exact Nat.le_of_lt (α.toOrderHom ⟨a.val, ha⟩).isLt
        · have hb : ¬ b.val < m₁.len + 1 := by have : a.val ≤ b.val := hab; omega
          dsimp only; rw [dif_neg ha, dif_neg hb] }

def lastVertex (m : SimplexCategory) : ⦋0⦌ ⟶ coneRightObj m :=
  SimplexCategory.const ⦋0⦌ (coneRightObj m) (Fin.last (m.len + 1))

def inclBase (m : SimplexCategory) : m ⟶ coneRightObj m :=
  SimplexCategory.Hom.mk
    { toFun := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      monotone' := fun _ _ h => h }

lemma inclBase_mk (n : ℕ) : inclBase ⦋n⦌ = SimplexCategory.δ (Fin.last (n + 1)) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  apply Fin.ext
  have h := Fin.succAbove_of_castSucc_lt (Fin.last (n + 1)) i (Fin.castSucc_lt_last i)
  exact (congrArg Fin.val h).symm

lemma coneRightMap_δ {n : ℕ} (i : Fin (n + 2)) :
    coneRightMap (SimplexCategory.δ i) = SimplexCategory.δ i.castSucc := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
  show (if h : t.val < n + 1 then (i.succAbove ⟨t.val, h⟩).castSucc else Fin.last (n + 2)).val =
    (i.castSucc.succAbove t).val
  by_cases ht : t.val < n + 1
  · simp only [dif_pos ht, Fin.val_castSucc]
    let t₀ : Fin (n + 1) := ⟨t.val, ht⟩
    by_cases hi : t.val < i.val
    · rw [Fin.succAbove_of_castSucc_lt i t₀ (Fin.lt_def.mpr (show t₀.val < i.val from hi)),
        Fin.succAbove_of_castSucc_lt i.castSucc t (Fin.lt_def.mpr hi)]; rfl
    · have hge : i.val ≤ t.val := Nat.le_of_not_lt hi
      rw [Fin.succAbove_of_le_castSucc i t₀ (Fin.le_def.mpr (show i.val ≤ t₀.val from hge)),
        Fin.succAbove_of_le_castSucc i.castSucc t (Fin.le_def.mpr hge)]; rfl
  · simp only [dif_neg ht, Fin.val_last]
    have htv : t.val = n + 1 := by have : t.val < n + 2 := t.isLt; omega
    have hge : i.castSucc ≤ t.castSucc :=
      Fin.le_def.mpr (show i.val ≤ t.val by have : i.val < n + 2 := i.isLt; omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ, htv]

lemma coneRightMap_σ {n : ℕ} (i : Fin (n + 1)) :
    coneRightMap (SimplexCategory.σ i) = SimplexCategory.σ i.castSucc := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
  show (if h : t.val < n + 2 then (i.predAbove ⟨t.val, h⟩).castSucc else Fin.last (n + 1)).val =
    (i.castSucc.predAbove t).val
  by_cases ht : t.val < n + 2
  · simp only [dif_pos ht, Fin.val_castSucc]
    let t₀ : Fin (n + 2) := ⟨t.val, ht⟩
    by_cases hi : t.val ≤ i.val
    · rw [Fin.predAbove_of_le_castSucc i t₀ (Fin.le_def.mpr (show t₀.val ≤ i.val from hi)),
        Fin.predAbove_of_le_castSucc i.castSucc t (Fin.le_def.mpr hi)]; rfl
    · have hgt : i.val < t.val := Nat.lt_of_not_le hi
      rw [Fin.predAbove_of_castSucc_lt i t₀ (Fin.lt_def.mpr (show i.val < t₀.val from hgt)),
        Fin.predAbove_of_castSucc_lt i.castSucc t (Fin.lt_def.mpr hgt)]; rfl
  · simp only [dif_neg ht, Fin.val_last]
    have htv : t.val = n + 2 := by have : t.val < n + 3 := t.isLt; omega
    have hgt : i.castSucc.castSucc < t :=
      Fin.lt_def.mpr (show i.val < t.val by have : i.val < n + 1 := i.isLt; omega)
    rw [Fin.predAbove_of_castSucc_lt _ _ hgt, Fin.val_pred, htv]; rfl

def overSSet (X : SSet.{0}) (z : X _⦋0⦌) : SSet.{0} where
  obj m := { τ : X.obj (Opposite.op (coneRightObj m.unop)) //
    X.map (lastVertex m.unop).op τ = z }
  map {m₁ m₂} α := TypeCat.ofHom (fun s =>
    ⟨X.map (coneRightMap α.unop).op s.1, by
      rw [← Functor.map_comp_apply, ← op_comp]
      have hc : lastVertex m₂.unop ≫ coneRightMap α.unop = lastVertex m₁.unop := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
        show (if h : (Fin.last (m₂.unop.len + 1)).val < m₂.unop.len + 1 then
          (α.unop.toOrderHom ⟨_, h⟩).castSucc else Fin.last (m₁.unop.len + 1)).val =
          m₁.unop.len + 1
        rw [dif_neg (by simp [Fin.last])]; rfl
      rw [hc]; exact s.2⟩)
  map_id m := congrArg TypeCat.ofHom (funext fun s => Subtype.ext (by
    have hid : coneRightMap (𝟙 m.unop) = 𝟙 (coneRightObj m.unop) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; apply Fin.ext
      show (if h : i.val < m.unop.len + 1 then (⟨i.val, h⟩ : Fin (m.unop.len + 1)).castSucc
        else Fin.last (m.unop.len + 1)).val = i.val
      split_ifs with h
      · rfl
      · have : i.val < m.unop.len + 2 := i.isLt; simp only [Fin.val_last]; omega
    change X.map (coneRightMap (𝟙 m.unop)).op s.1 = s.1
    rw [hid, op_id, X.map_id]; rfl))
  map_comp {m₁ m₂ m₃} α β := congrArg TypeCat.ofHom (funext fun s => Subtype.ext (by
    have hc : coneRightMap β.unop ≫ coneRightMap α.unop = coneRightMap (β.unop ≫ α.unop) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; apply Fin.ext
      have hval : ∀ {a b : SimplexCategory} (f : a ⟶ b) (t : Fin (a.len + 2)),
          ((coneRightMap f).toOrderHom t).val =
            if h : t.val < a.len + 1 then (f.toOrderHom ⟨t.val, h⟩).val else b.len + 1 := by
        intro a b f t
        show (if h : t.val < a.len + 1 then (f.toOrderHom ⟨t.val, h⟩).castSucc
          else Fin.last (b.len + 1)).val = _
        split_ifs <;> rfl
      change ((coneRightMap α.unop).toOrderHom ((coneRightMap β.unop).toOrderHom i)).val =
        ((coneRightMap (β.unop ≫ α.unop)).toOrderHom i).val
      rw [hval α.unop, hval (β.unop ≫ α.unop)]
      by_cases h : i.val < m₃.unop.len + 1
      · have hβ : ((coneRightMap β.unop).toOrderHom i).val =
            (β.unop.toOrderHom ⟨i.val, h⟩).val := by rw [hval β.unop, dif_pos h]
        have h2 : ((coneRightMap β.unop).toOrderHom i).val < m₂.unop.len + 1 := by
          rw [hβ]; exact (β.unop.toOrderHom ⟨i.val, h⟩).isLt
        rw [dif_pos h2, dif_pos h]
        exact congrArg (fun x => (α.unop.toOrderHom x).val) (Fin.ext hβ)
      · have h2 : ¬ ((coneRightMap β.unop).toOrderHom i).val < m₂.unop.len + 1 := by
          rw [hval β.unop, dif_neg h]; exact lt_irrefl _
        rw [dif_neg h2, dif_neg h]
    change X.map (coneRightMap (β.unop ≫ α.unop)).op s.1 =
      X.map (coneRightMap β.unop).op (X.map (coneRightMap α.unop).op s.1)
    rw [← hc, op_comp, Functor.map_comp_apply]))

def overProj (X : SSet.{0}) (z : X _⦋0⦌) : overSSet X z ⟶ X where
  app m := TypeCat.ofHom (fun s => X.map (inclBase m.unop).op s.1)
  naturality {m₁ m₂} α := by
    ext s
    have hc : inclBase m₂.unop ≫ coneRightMap α.unop = α.unop ≫ inclBase m₁.unop := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
      show (if h : t.val < m₂.unop.len + 1 then (α.unop.toOrderHom ⟨t.val, h⟩).castSucc
        else Fin.last _).val = (α.unop.toOrderHom t).val
      simp only [dif_pos t.isLt, Fin.val_castSucc]
    change X.map (inclBase m₂.unop).op (X.map (coneRightMap α.unop).op s.1) =
      X.map α.unop.op (X.map (inclBase m₁.unop).op s.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hc]

lemma overProj_isRightFibration (Q : SSet.{0}) [Quasicategory Q] (z : Q _⦋0⦌) :
    IsRightFibration (overProj Q z) := by
  refine ⟨?_, ?_⟩
  · intro x v hpx
    obtain ⟨w, hw0, hw2⟩ := fill2_1 x.1 v (by
      change Q.map (inclBase ⦋0⦌).op x.1 = Q.δ 0 v at hpx
      rw [inclBase_mk] at hpx; exact hpx.symm)
    have hwz : Q.map (lastVertex ⦋1⦌).op w = z := by
      have hlv : lastVertex ⦋0⦌ ≫ SimplexCategory.δ 0 = lastVertex ⦋1⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; rfl
      rw [← hlv, op_comp, Functor.map_comp_apply]; exact (congrArg _ hw0).trans x.2
    refine ⟨⟨w, hwz⟩, ?_, Subtype.ext ?_⟩
    · change Q.map (inclBase ⦋1⦌).op w = v; rw [inclBase_mk]; exact hw2
    · change Q.map (coneRightMap (SimplexCategory.δ 0)).op w = x.1
      rw [coneRightMap_δ]; exact hw0
  · intro n k hk F hcompat v hpF
    let G : ∀ j : Fin (n + 4), j ≠ k.castSucc → Q _⦋n + 2⦌ := fun j hj =>
      if hlast : j = Fin.last (n + 3) then v
      else (F ⟨j.val, by have := j.isLt; have : j.val ≠ n + 3 := fun e => hlast (Fin.ext e); omega⟩
        (fun he => hj (Fin.ext (show j.val = k.val from congrArg Fin.val he)))).1
    have hG_last : ∀ h, G (Fin.last (n + 3)) h = v := fun _ => dif_pos rfl
    have hG_cast : ∀ (j : Fin (n + 3)) (hj : j ≠ k) (h'), G j.castSucc h' = (F j hj).1 :=
      fun j _ _ => dif_neg (ne_of_lt (Fin.castSucc_lt_last j))
    obtain ⟨w, hw⟩ := horn_fill_faces (X := Q) k.castSucc
      (Fin.lt_def.mpr hk) (Fin.castSucc_lt_last k) G (by
        intro i j hij hi hj
        by_cases hjl : j = Fin.last (n + 2)
        · cases hjl
          have hi' : i ≠ k := fun he => hi (congrArg Fin.castSucc he)
          have h1 : G (Fin.last (n + 2)).succ hj = v := dif_pos rfl
          rw [h1, hG_cast i hi']
          have hp := hpF i hi'
          change Q.map (inclBase ⦋n + 1⦌).op (F i hi').1 = Q.δ i v at hp
          rw [inclBase_mk] at hp; exact hp.symm
        · have hjlt : j.val < n + 2 := by
            have := j.isLt; have : j.val ≠ n + 2 := fun e => hjl (Fin.ext e); omega
          let j₀ : Fin (n + 2) := ⟨j.val, hjlt⟩
          let i₀ : Fin (n + 2) := ⟨i.val, Nat.lt_of_le_of_lt (Fin.le_def.mp hij) hjlt⟩
          have hi₀ : i₀.castSucc ≠ k := fun he => hi (Fin.ext (show i.val = k.val from congrArg Fin.val he))
          have hj₀ : j₀.succ ≠ k := fun he => hj (Fin.ext (show j.val + 1 = k.val from congrArg Fin.val he))
          have hjeq : j.succ = j₀.succ.castSucc := Fin.ext rfl
          have hieq : i.castSucc = i₀.castSucc.castSucc := Fin.ext rfl
          have h1 : G j.succ hj = (F j₀.succ hj₀).1 :=
            dif_neg (by intro e; apply hjl; apply Fin.ext; have := congrArg Fin.val e; simp [Fin.last] at this ⊢; omega)
          have h2 : G i.castSucc hi = (F i₀.castSucc hi₀).1 :=
            dif_neg (ne_of_lt (Fin.castSucc_lt_last i))
          rw [h1, h2]
          have hc := congrArg Subtype.val (hcompat i₀ j₀ (Fin.le_def.mpr (Fin.le_def.mp hij)) hi₀ hj₀)
          change Q.map (coneRightMap (SimplexCategory.δ i₀)).op (F j₀.succ hj₀).1 =
            Q.map (coneRightMap (SimplexCategory.δ j₀)).op (F i₀.castSucc hi₀).1 at hc
          rw [coneRightMap_δ, coneRightMap_δ] at hc
          exact hc)
    have hwz : Q.map (lastVertex ⦋n + 2⦌).op w = z := by
      have hj0 : (0 : Fin (n + 3)) ≠ k := fun he => by rw [← he] at hk; simp at hk
      have hlv : lastVertex ⦋n + 1⦌ ≫ SimplexCategory.δ (0 : Fin (n + 4)) = lastVertex ⦋n + 2⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; rfl
      rw [← hlv, op_comp, Functor.map_comp_apply]
      have hf0 : Q.δ 0 w = (F 0 hj0).1 :=
        (hw (0 : Fin (n + 3)).castSucc (fun he => hj0 (Fin.castSucc_inj.mp he))).trans
          (dif_neg (ne_of_lt (Fin.castSucc_lt_last _)))
      exact (congrArg _ hf0).trans (F 0 hj0).2
    refine ⟨⟨w, hwz⟩, ?_, fun j hj => Subtype.ext ?_⟩
    · change Q.map (inclBase ⦋n + 2⦌).op w = v
      rw [inclBase_mk]
      exact (hw (Fin.last (n + 3)) (ne_of_gt (Fin.castSucc_lt_last k))).trans (hG_last _)
    · change Q.map (coneRightMap (SimplexCategory.δ j)).op w = (F j hj).1
      rw [coneRightMap_δ]
      exact (hw j.castSucc (fun he => hj (Fin.castSucc_inj.mp he))).trans
        (dif_neg (ne_of_lt (Fin.castSucc_lt_last _)))

lemma horn_to_faces {X : SSet.{0}} {n : ℕ} {k : Fin (n + 3)}
    (u : (Λ[n + 2, k] : SSet.{0}) ⟶ X) :
    ∀ (i j : Fin (n + 2)), i ≤ j → ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
      X.δ i (u.app (Opposite.op ⦋n + 1⦌) (horn.face k j.succ hj)) =
        X.δ j (u.app (Opposite.op ⦋n + 1⦌) (horn.face k i.castSucc hi)) := by
  intro i j hij hi hj
  have h1 := NatTrans.naturality_apply u (SimplexCategory.δ i).op (horn.face k j.succ hj)
  have h2 := NatTrans.naturality_apply u (SimplexCategory.δ j).op (horn.face k i.castSucc hi)
  have h3 : (Λ[n + 2, k] : SSet.{0}).map (SimplexCategory.δ i).op (horn.face k j.succ hj) =
      (Λ[n + 2, k] : SSet.{0}).map (SimplexCategory.δ j).op (horn.face k i.castSucc hi) :=
    Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.δ_comp_δ hij))
  exact h1.symm.trans ((congrArg _ h3).trans h2)

lemma hom_ext_of_horn_faces {X : SSet.{0}} {n : ℕ} {k : Fin (n + 3)}
    (u : (Λ[n + 2, k] : SSet.{0}) ⟶ X) (w : X _⦋n + 2⦌)
    (hw : ∀ (j : Fin (n + 3)) (hj : j ≠ k),
      X.δ j w = u.app (Opposite.op ⦋n + 1⦌) (horn.face k j hj)) :
    u = (Λ[n + 2, k]).ι ≫ SSet.yonedaEquiv.symm w := by
  apply horn.hom_ext
  intro j hj
  change u.app (Opposite.op ⦋n + 1⦌) (horn.face k j hj) =
    (SSet.yonedaEquiv.symm w).app (Opposite.op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ j))
  rw [← hw j hj]
  have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm w) (SimplexCategory.δ j).op
    (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
  have htop : (SSet.yonedaEquiv.symm w).app (Opposite.op ⦋n + 2⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) = w :=
    SSet.yonedaEquiv.apply_symm_apply w
  rw [htop] at hnat
  exact hnat

lemma quasicategory_of_rightFib {X Y : SSet.{0}} [Quasicategory Y]
    {p : X ⟶ Y} (hp : IsRightFibration p) : Quasicategory X where
  hornFilling' {n k} u h0 hk := by
    obtain ⟨σY, hσY⟩ := Quasicategory.hornFilling h0 hk (u ≫ p)
    obtain ⟨w, _, hw⟩ := hp.2 k (Fin.lt_def.mp h0)
      (fun j hj => u.app (Opposite.op ⦋n + 1⦌) (horn.face k j hj))
      (horn_to_faces u) (SSet.yonedaEquiv σY) (fun j hj => by
        change (u ≫ p).app (Opposite.op ⦋n + 1⦌) (horn.face k j hj) = Y.δ j (SSet.yonedaEquiv σY)
        rw [hσY]
        exact NatTrans.naturality_apply σY (SimplexCategory.δ j).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)))
    exact ⟨SSet.yonedaEquiv.symm w, hom_ext_of_horn_faces u w hw⟩

def relSliceTarget {X Y : SSet.{0}} (p : X ⟶ Y) (z : X _⦋0⦌) : SSet.{0} where
  obj m := { pair : X.obj m × (overSSet Y (p.app _ z)).obj m //
    p.app m pair.1 = (overProj Y (p.app _ z)).app m pair.2 }
  map α := TypeCat.ofHom (fun s =>
    ⟨(X.map α s.1.1, (overSSet Y (p.app _ z)).map α s.1.2), by
      have h1 := NatTrans.naturality_apply p α s.1.1
      have h2 := NatTrans.naturality_apply (overProj Y (p.app _ z)) α s.1.2
      exact h1.trans ((congrArg (Y.map α) s.2).trans h2.symm)⟩)
  map_id _ := congrArg TypeCat.ofHom (funext fun s => Subtype.ext (Prod.ext
    (by simp) (by simp)))
  map_comp f g := congrArg TypeCat.ofHom (funext fun s => Subtype.ext (Prod.ext
    (Functor.map_comp_apply X f g s.1.1)
    (Functor.map_comp_apply (overSSet Y (p.app _ z)) f g s.1.2)))

def relSliceProj {X Y : SSet.{0}} (p : X ⟶ Y) (z : X _⦋0⦌) :
    overSSet X z ⟶ relSliceTarget p z where
  app m := TypeCat.ofHom (fun s =>
    ⟨((overProj X z).app m s,
      ⟨p.app _ s.1, (NatTrans.naturality_apply p (lastVertex m.unop).op s.1).symm.trans
        (congrArg _ s.2)⟩),
      NatTrans.naturality_apply p (inclBase m.unop).op s.1⟩)
  naturality {m₁ m₂} α := by
    apply congrArg TypeCat.ofHom; funext s; apply Subtype.ext; apply Prod.ext
    · exact NatTrans.naturality_apply (overProj X z) α s
    · apply Subtype.ext
      exact NatTrans.naturality_apply p (coneRightMap α.unop).op s.1

lemma relSliceTarget_quasicategory {X Y : SSet.{0}} [Quasicategory Y]
    {p : X ⟶ Y} (hp : IsRightFibration p) (z : X _⦋0⦌) :
    Quasicategory (relSliceTarget p z) := by
  have : Quasicategory X := quasicategory_of_rightFib hp
  refine { hornFilling' := fun {n k} u h0 hk => ?_ }
  let pr1 : relSliceTarget p z ⟶ X := { app := fun _ => TypeCat.ofHom (fun s => s.1.1) }
  let pr2 : relSliceTarget p z ⟶ overSSet Y (p.app _ z) :=
    { app := fun _ => TypeCat.ofHom (fun s => s.1.2) }
  obtain ⟨σX, hσX⟩ := Quasicategory.hornFilling h0 hk (u ≫ pr1)
  let wX : X _⦋n + 2⦌ := SSet.yonedaEquiv σX
  have hwX : ∀ (j : Fin (n + 3)) (hj : j ≠ k),
      X.δ j wX = (u.app (Opposite.op ⦋n + 1⦌) (horn.face k j hj)).1.1 := fun j hj => by
    have h : (u ≫ pr1).app (Opposite.op ⦋n + 1⦌) (horn.face k j hj) = X.δ j wX := by
      rw [hσX]
      exact NatTrans.naturality_apply σX (SimplexCategory.δ j).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
    exact h.symm
  obtain ⟨wY, hpwY, hwY⟩ := (overProj_isRightFibration Y (p.app _ z)).2 k (Fin.lt_def.mp h0)
    (fun j hj => (u.app (Opposite.op ⦋n + 1⦌) (horn.face k j hj)).1.2)
    (horn_to_faces (u ≫ pr2)) (p.app _ wX) (fun j hj => by
      exact ((p_δ p j wX).symm.trans
        ((congrArg _ (hwX j hj)).trans (u.app (Opposite.op ⦋n + 1⦌) (horn.face k j hj)).2)).symm)
  let w : (relSliceTarget p z) _⦋n + 2⦌ := ⟨(wX, wY), hpwY.symm⟩
  refine ⟨SSet.yonedaEquiv.symm w, hom_ext_of_horn_faces u w (fun j hj => ?_)⟩
  apply Subtype.ext; apply Prod.ext
  · exact hwX j hj
  · exact hwY j hj

lemma relSliceProj_isRightFibration {X Y : SSet.{0}} {p : X ⟶ Y}
    (hp : IsRightFibration p) (z : X _⦋0⦌) :
    IsRightFibration (relSliceProj p z) := by
  refine ⟨?_, ?_⟩
  · intro x v hpx
    obtain ⟨w, hpw, hw0, hw2⟩ := lift2_1 hp x.1 v.1.1 v.1.2.1 (by
      have h := congrArg (fun s => s.1.1) hpx
      change X.map (inclBase ⦋0⦌).op x.1 = X.δ 0 v.1.1 at h
      rw [inclBase_mk] at h; exact h.symm) (by
      have h := congrArg (fun s => s.1.2.1) hpx
      change p.app _ x.1 = Y.map (coneRightMap (SimplexCategory.δ 0)).op v.1.2.1 at h
      rw [coneRightMap_δ] at h; exact h) (by
      have h := v.2
      change p.app _ v.1.1 = Y.map (inclBase ⦋1⦌).op v.1.2.1 at h
      rw [inclBase_mk] at h; exact h)
    have hwz : X.map (lastVertex ⦋1⦌).op w = z := by
      have hlv : lastVertex ⦋0⦌ ≫ SimplexCategory.δ 0 = lastVertex ⦋1⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; rfl
      rw [← hlv, op_comp, Functor.map_comp_apply]; exact (congrArg _ hw0).trans x.2
    refine ⟨⟨w, hwz⟩, ?_, Subtype.ext ?_⟩
    · apply Subtype.ext; apply Prod.ext
      · change X.map (inclBase ⦋1⦌).op w = v.1.1; rw [inclBase_mk]; exact hw2
      · exact Subtype.ext hpw
    · change X.map (coneRightMap (SimplexCategory.δ 0)).op w = x.1
      rw [coneRightMap_δ]; exact hw0
  · intro n k hk F hcompat v hpF
    let G : ∀ j : Fin (n + 4), j ≠ k.castSucc → X _⦋n + 2⦌ := fun j hj =>
      if hlast : j = Fin.last (n + 3) then v.1.1
      else (F ⟨j.val, by have := j.isLt; have : j.val ≠ n + 3 := fun e => hlast (Fin.ext e); omega⟩
        (fun he => hj (Fin.ext (show j.val = k.val from congrArg Fin.val he)))).1
    have hG_last : ∀ h, G (Fin.last (n + 3)) h = v.1.1 := fun _ => dif_pos rfl
    have hG_cast : ∀ (j : Fin (n + 3)) (hj : j ≠ k) (h'), G j.castSucc h' = (F j hj).1 :=
      fun j _ _ => dif_neg (ne_of_lt (Fin.castSucc_lt_last j))
    obtain ⟨w, hpw, hw⟩ := hp.2 k.castSucc hk G (by
      intro i j hij hi hj
      by_cases hjl : j = Fin.last (n + 2)
      · cases hjl
        have hi' : i ≠ k := fun he => hi (congrArg Fin.castSucc he)
        have h1 : G (Fin.last (n + 2)).succ hj = v.1.1 := dif_pos rfl
        rw [h1, hG_cast i hi']
        have hp' := congrArg (fun s => s.1.1) (hpF i hi')
        change X.map (inclBase ⦋n + 1⦌).op (F i hi').1 = X.δ i v.1.1 at hp'
        rw [inclBase_mk] at hp'; exact hp'.symm
      · have hjlt : j.val < n + 2 := by
          have := j.isLt; have : j.val ≠ n + 2 := fun e => hjl (Fin.ext e); omega
        let j₀ : Fin (n + 2) := ⟨j.val, hjlt⟩
        let i₀ : Fin (n + 2) := ⟨i.val, Nat.lt_of_le_of_lt (Fin.le_def.mp hij) hjlt⟩
        have hi₀ : i₀.castSucc ≠ k := fun he => hi (Fin.ext (show i.val = k.val from congrArg Fin.val he))
        have hj₀ : j₀.succ ≠ k := fun he => hj (Fin.ext (show j.val + 1 = k.val from congrArg Fin.val he))
        have hjeq : j.succ = j₀.succ.castSucc := Fin.ext rfl
        have hieq : i.castSucc = i₀.castSucc.castSucc := Fin.ext rfl
        have h1 : G j.succ hj = (F j₀.succ hj₀).1 := by
          simp only [hjeq]; exact hG_cast j₀.succ hj₀ _
        have h2 : G i.castSucc hi = (F i₀.castSucc hi₀).1 := by
          simp only [hieq]; exact hG_cast i₀.castSucc hi₀ _
        rw [h1, h2]
        have hc := congrArg Subtype.val (hcompat i₀ j₀ (Fin.le_def.mpr (Fin.le_def.mp hij)) hi₀ hj₀)
        change X.map (coneRightMap (SimplexCategory.δ i₀)).op (F j₀.succ hj₀).1 =
          X.map (coneRightMap (SimplexCategory.δ j₀)).op (F i₀.castSucc hi₀).1 at hc
        rw [coneRightMap_δ, coneRightMap_δ] at hc; exact hc)
      v.1.2.1 (fun j hj => by
        by_cases hjl : j = Fin.last (n + 3)
        · subst hjl; rw [hG_last]
          have h := v.2
          change p.app _ v.1.1 = Y.map (inclBase ⦋n + 2⦌).op v.1.2.1 at h
          rw [inclBase_mk] at h; exact h
        · let j₀ : Fin (n + 3) :=
            ⟨j.val, by have := j.isLt; have : j.val ≠ n + 3 := fun e => hjl (Fin.ext e); omega⟩
          have hj₀ : j₀ ≠ k := fun he => hj (Fin.ext (show j.val = k.val from congrArg Fin.val he))
          have hG0 : G j hj = (F j₀ hj₀).1 := dif_neg hjl
          rw [hG0]
          have hjeq : j = j₀.castSucc := Fin.ext rfl
          rw [hjeq]
          have h := congrArg (fun s => s.1.2.1) (hpF j₀ hj₀)
          change p.app _ (F j₀ hj₀).1 =
            Y.map (coneRightMap (SimplexCategory.δ j₀)).op v.1.2.1 at h
          rw [coneRightMap_δ] at h; exact h)
    have hwz : X.map (lastVertex ⦋n + 2⦌).op w = z := by
      have hj0 : (0 : Fin (n + 3)) ≠ k := fun he => by rw [← he] at hk; simp at hk
      have hlv : lastVertex ⦋n + 1⦌ ≫ SimplexCategory.δ (0 : Fin (n + 4)) = lastVertex ⦋n + 2⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; rfl
      rw [← hlv, op_comp, Functor.map_comp_apply]
      have hf0 : X.δ 0 w = (F 0 hj0).1 :=
        (hw (0 : Fin (n + 3)).castSucc (fun he => hj0 (Fin.castSucc_inj.mp he))).trans
          (dif_neg (ne_of_lt (Fin.castSucc_lt_last _)))
      exact (congrArg _ hf0).trans (F 0 hj0).2
    refine ⟨⟨w, hwz⟩, ?_, fun j hj => Subtype.ext ?_⟩
    · apply Subtype.ext; apply Prod.ext
      · change X.map (inclBase ⦋n + 2⦌).op w = v.1.1
        rw [inclBase_mk]
        exact (hw (Fin.last (n + 3)) (ne_of_gt (Fin.castSucc_lt_last k))).trans (hG_last _)
      · exact Subtype.ext hpw
    · change X.map (coneRightMap (SimplexCategory.δ j)).op w = (F j hj).1
      rw [coneRightMap_δ]
      exact (hw j.castSucc (fun he => hj (Fin.castSucc_inj.mp he))).trans
        (dif_neg (ne_of_lt (Fin.castSucc_lt_last _)))

lemma overSSet_isQuasiIso {X : SSet.{0}} [Quasicategory X] (z : X _⦋0⦌)
    (F : (overSSet X z) _⦋1⦌) (hiso : IsQuasiIso (X.δ 2 F.1)) :
    IsQuasiIso F := by
  have rightInv : ∀ (A : (overSSet X z) _⦋1⦌), IsQuasiIso (X.δ 2 A.1) →
      ∃ (B : (overSSet X z) _⦋1⦌) (W : (overSSet X z) _⦋2⦌),
        IsQuasiIso (X.δ 2 B.1) ∧
        (overSSet X z).δ 2 W = B ∧ (overSSet X z).δ 0 W = A ∧
        (overSSet X z).δ 1 W = (overSSet X z).σ 0 ((overSSet X z).δ 0 A) := by
    intro A ⟨g, α, β, hα2, hα0, hα1, hβ2, hβ0, hβ1⟩
    set f := X.δ 2 A.1
    set u1 := X.δ 0 A.1
    have hu1_1 : X.δ 1 u1 = X.δ 0 f := (dd (X := X) 0 2 1 0 (by simp) rfl rfl A.1).symm
    obtain ⟨W, hW0, hW1, hW3⟩ := fill3_2 A.1 (X.σ 0 u1) β
      (d0_s01 u1) hβ0 (by rw [hβ1, d2_s01, hu1_1])
    have hWz : X.map (lastVertex ⦋2⦌).op W = z := by
      have hlv : lastVertex ⦋1⦌ ≫ SimplexCategory.δ 0 = lastVertex ⦋2⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; rfl
      rw [← hlv, op_comp, Functor.map_comp_apply]; exact (congrArg _ hW0).trans A.2
    let W' : (overSSet X z) _⦋2⦌ := ⟨W, hWz⟩
    let B' : (overSSet X z) _⦋1⦌ := (overSSet X z).δ 2 W'
    have hB2 : X.δ 2 B'.1 = g := by
      change X.δ 2 (X.map (coneRightMap (SimplexCategory.δ 2)).op W) = g
      rw [coneRightMap_δ]
      exact (dd (X := X) 2 3 2 2 (by simp) rfl rfl W).symm.trans (by rw [hW3, hβ2])
    have hg_iso : IsQuasiIso g := by
      have hg1 : X.δ 1 g = X.δ 0 f := by
        rw [← hβ2, dd 1 2 1 1 (by simp) rfl rfl β, hβ1, d1_s00]
      have hg0 : X.δ 0 g = X.δ 1 f := by
        rw [← hα0, ← dd 0 1 0 0 (by simp) rfl rfl α, hα1, d0_s00]
      exact ⟨f, β, α, hβ2, hβ0, hg1 ▸ hβ1, hα2, hα0, hg0 ▸ hα1⟩
    refine ⟨B', W', hB2 ▸ hg_iso, rfl, Subtype.ext ?_, Subtype.ext ?_⟩
    · change X.map (coneRightMap (SimplexCategory.δ 0)).op W = A.1
      rw [coneRightMap_δ]; exact hW0
    · change X.map (coneRightMap (SimplexCategory.δ 1)).op W =
        X.map (coneRightMap (SimplexCategory.σ 0)).op
          (X.map (coneRightMap (SimplexCategory.δ 0)).op A.1)
      rw [coneRightMap_δ, coneRightMap_σ, coneRightMap_δ]; exact hW1
  obtain ⟨G, W1, hGiso, hW12, hW10, hW11⟩ := rightInv F hiso
  obtain ⟨F', W2, _, hW22, hW20, hW21⟩ := rightInv G hGiso
  have : Quasicategory (overSSet X z) :=
    quasicategory_of_rightFib (overProj_isRightFibration X z)
  let Z := overSSet X z
  have hG1 : Z.δ 1 G = Z.δ 0 F := by
    rw [← hW12, dd (X := Z) 1 2 1 1 (by simp) rfl rfl W1, hW11, d1_s00]
  have hG0 : Z.δ 0 G = Z.δ 1 F := by
    rw [← hW12, dd (X := Z) 0 2 1 0 (by simp) rfl rfl W1, hW10]
  obtain ⟨T1, hT10, hT11, hT13⟩ := fill3_2 (Y := Z) W1 (Z.σ 0 F) W2
    (by rw [d0_s01, hW10]) (by rw [hW20, hW12]) (by rw [hW21, d2_s01, hG0])
  have hd2T1_0 : Z.δ 0 (Z.δ 2 T1) = Z.σ 0 (Z.δ 0 F) := by
    rw [dd (X := Z) 0 2 1 0 (by simp) rfl rfl T1, hT10, hW11]
  have hd2T1_1 : Z.δ 1 (Z.δ 2 T1) = F := by
    rw [dd (X := Z) 1 2 1 1 (by simp) rfl rfl T1, hT11, d1_s01]
  have hd2T1_2 : Z.δ 2 (Z.δ 2 T1) = F' := by
    rw [← dd (X := Z) 2 3 2 2 (by simp) rfl rfl T1, hT13, hW22]
  obtain ⟨T2, hT20, hT22, hT23⟩ := fill3_1 (Y := Z) (Z.σ 0 G) W2 (Z.δ 2 T1)
    (by rw [hW20, d1_s01]) (by rw [hd2T1_0, d2_s01, hG1]) (by rw [hd2T1_2, hW22])
  refine ⟨G, Z.δ 1 T2, W1, ?_, ?_, ?_, hW12, hW10, hW11⟩
  · rw [← dd (X := Z) 1 3 2 1 (by simp) rfl rfl T2, hT23, hd2T1_1]
  · rw [dd (X := Z) 0 1 0 0 (by simp) rfl rfl T2, hT20, d0_s01]
  · rw [← dd (X := Z) 1 2 1 1 (by simp) rfl rfl T2, hT22, hW21, hG0]

def edge01 (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t => ⟨t.val, show t.val < n + 2 by have : t.val < 2 := t.isLt; omega⟩
      monotone' := fun _ _ h => h }

/-- Joyal's special left horn lifting theorem for right fibrations (all `n >= 2`). -/
theorem rightFib_special_left :
    ∀ (m : ℕ) {X Y : SSet.{0}} [Quasicategory Y] {p : X ⟶ Y},
      IsRightFibration p →
      ∀ (F : ∀ j : Fin (m + 3), j ≠ 0 → X _⦋m + 1⦌),
        (∀ (i j : Fin (m + 2)), i ≤ j →
          ∀ (hi : i.castSucc ≠ 0) (hj : j.succ ≠ 0),
            X.δ i (F j.succ hj) = X.δ j (F i.castSucc hi)) →
        IsQuasiIso (X.map (edge01 m).op (F (Fin.last (m + 2)) (Fin.last_pos.ne'))) →
        ∀ (v : Y _⦋m + 2⦌),
          (∀ (j : Fin (m + 3)) (hj : j ≠ 0), p.app _ (F j hj) = Y.δ j v) →
          ∃ w : X _⦋m + 2⦌,
            p.app _ w = v ∧ ∀ (j : Fin (m + 3)) (hj : j ≠ 0), X.δ j w = F j hj
  | 0, X, Y, _, p, hp, F, hcompat, hiso, v, hpF => by
    have heq : edge01 0 = 𝟙 ⦋1⦌ := by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; rfl
    rw [heq, op_id, X.map_id] at hiso
    have h12 := hcompat 1 1 (le_refl 1) (by simp) (by simp)
    obtain ⟨w, hpw, hw1, hw2⟩ := rightFib_special_left_two hp (F 1 (by simp)) (F 2 (by simp))
      h12 hiso v (hpF 1 (by simp)) (hpF 2 (by simp))
    refine ⟨w, hpw, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hw1
    · exact hw2
  | m + 1, X, Y, _, p, hp, F, hcompat, hiso, v, hpF => by
    have : Quasicategory X := quasicategory_of_rightFib hp
    let lv : ⦋0⦌ ⟶ ⦋m + 2⦌ := lastVertex ⦋m + 1⦌
    let h10 : (1 : Fin (m + 4)) ≠ 0 := by simp
    let z : X _⦋0⦌ := X.map lv.op (F 1 h10)
    have hzF : ∀ (j : Fin (m + 3)) (hj : j ≠ 0),
        X.map lv.op (F j.castSucc (Fin.castSucc_ne_zero_iff.mpr hj)) = z := by
      intro j hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
      by_cases hj1 : j.val = 1
      · have : j.castSucc = (1 : Fin (m + 4)) := Fin.ext hj1
        simp only [this]; rfl
      · let j' : Fin (m + 3) := ⟨j.val - 1, by have := j.isLt; omega⟩
        let i1 : Fin (m + 3) := ⟨1, by omega⟩
        have hjj : j'.succ = j.castSucc := Fin.ext (by dsimp [j']; omega)
        have hi1 : i1.castSucc = (1 : Fin (m + 4)) := Fin.ext rfl
        have hcmp := hcompat i1 j' (Fin.le_def.mpr (show 1 ≤ j.val - 1 by omega))
          (by rw [hi1]; exact h10) (by rw [hjj]; exact Fin.castSucc_ne_zero_iff.mpr hj)
        have hlv_δ : ∀ (r : Fin (m + 3)), r.val < m + 2 →
            lastVertex ⦋m⦌ ≫ SimplexCategory.δ r = lv := fun r hr => by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
          change (r.succAbove (Fin.last (m + 1))).val = m + 2
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [Fin.last]; omega))]
          rfl
        have hA : X.map (lastVertex ⦋m⦌).op (X.δ i1 (F j'.succ (by rw [hjj]; exact Fin.castSucc_ne_zero_iff.mpr hj))) =
            X.map lv.op (F j.castSucc (Fin.castSucc_ne_zero_iff.mpr hj)) := by
          simp only [hjj, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, hlv_δ i1 (show 1 < m + 2 by omega)]
        have hB : X.map (lastVertex ⦋m⦌).op (X.δ j' (F i1.castSucc (by rw [hi1]; exact h10))) = z := by
          simp only [hi1, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, hlv_δ j' (show j.val - 1 < m + 2 by have := j.isLt; omega)]; rfl
        exact hA.symm.trans ((congrArg (X.map (lastVertex ⦋m⦌).op) hcmp).trans hB)
    have : Quasicategory (relSliceTarget p z) := relSliceTarget_quasicategory hp z
    let F' : ∀ j : Fin (m + 3), j ≠ 0 → (overSSet X z) _⦋m + 1⦌ := fun j hj =>
      ⟨F j.castSucc (Fin.castSucc_ne_zero_iff.mpr hj), hzF j hj⟩
    have hcompat' : ∀ (i j : Fin (m + 2)), i ≤ j →
        ∀ (hi : i.castSucc ≠ 0) (hj : j.succ ≠ 0),
          (overSSet X z).δ i (F' j.succ hj) = (overSSet X z).δ j (F' i.castSucc hi) := by
      intro i j hij hi hj; apply Subtype.ext
      change X.map (coneRightMap (SimplexCategory.δ i)).op (F j.succ.castSucc _) =
        X.map (coneRightMap (SimplexCategory.δ j)).op (F i.castSucc.castSucc _)
      rw [coneRightMap_δ, coneRightMap_δ]
      exact hcompat i.castSucc j.castSucc (Fin.le_def.mpr (Fin.le_def.mp hij))
        (Fin.castSucc_ne_zero_iff.mpr hi)
        (show j.castSucc.succ ≠ 0 from Fin.succ_ne_zero _)
    have hiso' : IsQuasiIso ((overSSet X z).map (edge01 m).op
        (F' (Fin.last (m + 2)) (Fin.last_pos.ne'))) := by
      apply overSSet_isQuasiIso
      change IsQuasiIso (X.map (SimplexCategory.δ (2 : Fin 3)).op
        (X.map (coneRightMap (edge01 m)).op (F (Fin.last (m + 2)).castSucc _)))
      rw [← Functor.map_comp_apply, ← op_comp]
      let jb : Fin (m + 3) := Fin.last (m + 2)
      have he1 : SimplexCategory.δ (2 : Fin 3) ≫ coneRightMap (edge01 m) =
          edge01 m ≫ SimplexCategory.δ jb := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
        fin_cases t
        · change (if h : 0 < m + 2 then 0 else m + 2) = (jb.succAbove 0).val
          rw [dif_pos (by omega), Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
        · change (if h : 1 < m + 2 then 1 else m + 2) = (jb.succAbove 1).val
          rw [dif_pos (by omega), Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
      have he2 : edge01 m ≫ SimplexCategory.δ jb = edge01 (m + 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
        fin_cases t
        · change (jb.succAbove 0).val = 0
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
        · change (jb.succAbove 1).val = 1
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
      have hcmp := (hcompat jb jb (le_refl jb)
        (Fin.castSucc_ne_zero_iff.mpr (Fin.last_pos.ne')) (Fin.succ_ne_zero jb)).symm
      rw [he1, op_comp, Functor.map_comp_apply]
      change IsQuasiIso (X.map (edge01 m).op (X.δ jb (F jb.castSucc _)))
      rw [hcmp]
      change IsQuasiIso (X.map (edge01 m).op (X.map (SimplexCategory.δ jb).op _))
      rw [← Functor.map_comp_apply, ← op_comp, he2]
      exact hiso
    have hvz : Y.map (lastVertex ⦋m + 2⦌).op v = p.app _ z := by
      have hlv : lv ≫ SimplexCategory.δ (1 : Fin (m + 4)) = lastVertex ⦋m + 2⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
        change ((1 : Fin (m + 4)).succAbove (Fin.last (m + 2))).val = m + 3
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [Fin.last]))]; rfl
      rw [← hlv, op_comp, Functor.map_comp_apply]
      change Y.map lv.op (Y.δ 1 v) = p.app _ (X.map lv.op (F 1 h10))
      rw [← hpF 1 h10]
      exact (NatTrans.naturality_apply p lv.op (F 1 h10)).symm
    let v' : (relSliceTarget p z) _⦋m + 2⦌ :=
      ⟨(F (Fin.last (m + 3)) (Fin.last_pos.ne'), ⟨v, hvz⟩), by
        change p.app _ _ = Y.map (inclBase ⦋m + 2⦌).op v
        rw [inclBase_mk]; exact hpF (Fin.last (m + 3)) (Fin.last_pos.ne')⟩
    obtain ⟨w', hpw', hw'⟩ := rightFib_special_left m
      (relSliceProj_isRightFibration hp z) F' hcompat' hiso' v' (fun j hj => by
        apply Subtype.ext; apply Prod.ext
        · change X.map (inclBase ⦋m + 1⦌).op (F j.castSucc _) = X.δ j (F (Fin.last (m + 3)) _)
          rw [inclBase_mk]
          exact (hcompat j (Fin.last (m + 2)) (Fin.le_last j)
            (Fin.castSucc_ne_zero_iff.mpr hj) (Fin.succ_ne_zero _)).symm
        · apply Subtype.ext
          change p.app _ (F j.castSucc _) = Y.map (coneRightMap (SimplexCategory.δ j)).op v
          rw [coneRightMap_δ]; exact hpF j.castSucc (Fin.castSucc_ne_zero_iff.mpr hj))
    refine ⟨w'.1, congrArg (fun s => s.1.2.1) hpw', fun j hj => ?_⟩
    by_cases hjl : j = Fin.last (m + 3)
    · subst hjl
      have h := congrArg (fun s => s.1.1) hpw'
      change X.map (inclBase ⦋m + 2⦌).op w'.1 = _ at h
      rw [inclBase_mk] at h; exact h
    · let j₀ : Fin (m + 3) :=
        ⟨j.val, by have := j.isLt; have : j.val ≠ m + 3 := fun e => hjl (Fin.ext e); omega⟩
      have hj₀ : j₀ ≠ 0 := fun e => hj (Fin.ext (show j.val = 0 from congrArg Fin.val e))
      have hjeq : j = j₀.castSucc := Fin.ext rfl
      rw [show X.δ j w'.1 = X.δ j₀.castSucc w'.1 by rw [hjeq],
        show F j hj = F j₀.castSucc (hjeq ▸ hj) by congr 1]
      have h := congrArg Subtype.val (hw' j₀ hj₀)
      change X.map (coneRightMap (SimplexCategory.δ j₀)).op w'.1 = _ at h
      rw [coneRightMap_δ] at h; exact h

/-- Joyal's Special Left Horn Theorem (Joyal 2002; Lurie HTT Prop. 1.2.4.3): in any
quasi-category `Q`, every left horn `Λ[m + 2, 0] ⟶ Q` (`m >= 0`) whose `0 -> 1` edge is a
quasi-isomorphism admits a filler `Δ[m + 2] ⟶ Q`. -/
theorem special_left_horn_faces {Q : SSet.{0}} [Quasicategory Q] (m : ℕ)
    (F : ∀ j : Fin (m + 3), j ≠ 0 → Q _⦋m + 1⦌)
    (hcompat : ∀ (i j : Fin (m + 2)), i ≤ j →
      ∀ (hi : i.castSucc ≠ 0) (hj : j.succ ≠ 0),
        Q.δ i (F j.succ hj) = Q.δ j (F i.castSucc hi))
    (hiso : IsQuasiIso (Q.map (edge01 m).op (F (Fin.last (m + 2)) (Fin.last_pos.ne')))) :
    ∃ w : Q _⦋m + 2⦌, ∀ (j : Fin (m + 3)) (hj : j ≠ 0), Q.δ j w = F j hj := by
  cases m with
  | zero =>
    have heq : edge01 0 = 𝟙 ⦋1⦌ := by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; rfl
    have hiso0 : IsQuasiIso (F 2 (by simp)) := by
      rw [heq, op_id, Q.map_id] at hiso; exact hiso
    set c := F 1 (by simp)
    set f := F 2 (by simp)
    have hcf : Q.δ 1 f = Q.δ 1 c := hcompat 1 1 (le_refl 1) (by simp) (by simp)
    obtain ⟨g, α, _, hα2, hα0, hα1, _, _, _⟩ := hiso0
    have hg0 : Q.δ 0 g = Q.δ 1 f := by
      rw [← hα0, ← dd 0 1 0 0 (by simp) rfl rfl α, hα1, d0_s00]
    obtain ⟨Lgc, hLgc0, hLgc2⟩ := fill2_1 c g (by rw [hg0, hcf])
    obtain ⟨D, _, hD1, hD3⟩ := fill3_2 Lgc (Q.σ 0 c) α
      (by rw [d0_s01, hLgc0]) (by rw [hα0, hLgc2]) (by rw [hα1, d2_s01, hcf])
    refine ⟨Q.δ 2 D, fun j hj => ?_⟩
    have hw1 : Q.δ 1 (Q.δ 2 D) = c := by rw [dd (X := Q) 1 2 1 1 (by simp) rfl rfl D, hD1, d1_s01]
    have hw2 : Q.δ 2 (Q.δ 2 D) = f := by rw [← dd (X := Q) 2 3 2 2 (by simp) rfl rfl D, hD3, hα2]
    fin_cases j
    · exact absurd rfl hj
    · exact hw1
    · exact hw2
  | succ m =>
    -- Slice over the last vertex `z = F(1)(last)` and invoke `rightFib_special_left m`!
    let lv : ⦋0⦌ ⟶ ⦋m + 2⦌ := lastVertex ⦋m + 1⦌
    let h10 : (1 : Fin (m + 4)) ≠ 0 := by simp
    let z : Q _⦋0⦌ := Q.map lv.op (F 1 h10)
    have hzF : ∀ (j : Fin (m + 3)) (hj : j ≠ 0),
        Q.map lv.op (F j.castSucc (Fin.castSucc_ne_zero_iff.mpr hj)) = z := by
      intro j hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
      by_cases hj1 : j.val = 1
      · have : j.castSucc = (1 : Fin (m + 4)) := Fin.ext hj1; simp only [this]; rfl
      · let j' : Fin (m + 3) := ⟨j.val - 1, by have := j.isLt; omega⟩
        let i1 : Fin (m + 3) := ⟨1, by omega⟩
        have hjj : j'.succ = j.castSucc := Fin.ext (by dsimp [j']; omega)
        have hi1 : i1.castSucc = (1 : Fin (m + 4)) := Fin.ext rfl
        have hcmp := hcompat i1 j' (Fin.le_def.mpr (show 1 ≤ j.val - 1 by omega))
          (by rw [hi1]; exact h10) (by rw [hjj]; exact Fin.castSucc_ne_zero_iff.mpr hj)
        have hlv_δ : ∀ (r : Fin (m + 3)), r.val < m + 2 →
            lastVertex ⦋m⦌ ≫ SimplexCategory.δ r = lv := fun r hr => by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
          change (r.succAbove (Fin.last (m + 1))).val = m + 2
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [Fin.last]; omega))]
          rfl
        have hA : Q.map (lastVertex ⦋m⦌).op
            (Q.δ i1 (F j'.succ (by rw [hjj]; exact Fin.castSucc_ne_zero_iff.mpr hj))) =
            Q.map lv.op (F j.castSucc (Fin.castSucc_ne_zero_iff.mpr hj)) := by
          simp only [hjj, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp,
            hlv_δ i1 (show 1 < m + 2 by omega)]
        have hB : Q.map (lastVertex ⦋m⦌).op (Q.δ j' (F i1.castSucc (by rw [hi1]; exact h10))) = z := by
          simp only [hi1, SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp,
            hlv_δ j' (show j.val - 1 < m + 2 by have := j.isLt; omega)]; rfl
        exact hA.symm.trans ((congrArg (Q.map (lastVertex ⦋m⦌).op) hcmp).trans hB)
    let F' : ∀ j : Fin (m + 3), j ≠ 0 → (overSSet Q z) _⦋m + 1⦌ := fun j hj =>
      ⟨F j.castSucc (Fin.castSucc_ne_zero_iff.mpr hj), hzF j hj⟩
    have hcompat' : ∀ (i j : Fin (m + 2)), i ≤ j →
        ∀ (hi : i.castSucc ≠ 0) (hj : j.succ ≠ 0),
          (overSSet Q z).δ i (F' j.succ hj) = (overSSet Q z).δ j (F' i.castSucc hi) := by
      intro i j hij hi hj; apply Subtype.ext
      change Q.map (coneRightMap (SimplexCategory.δ i)).op (F j.succ.castSucc _) =
        Q.map (coneRightMap (SimplexCategory.δ j)).op (F i.castSucc.castSucc _)
      rw [coneRightMap_δ, coneRightMap_δ]
      exact hcompat i.castSucc j.castSucc (Fin.le_def.mpr (Fin.le_def.mp hij))
        (Fin.castSucc_ne_zero_iff.mpr hi) (Fin.succ_ne_zero _)
    have hiso' : IsQuasiIso ((overSSet Q z).map (edge01 m).op
        (F' (Fin.last (m + 2)) (Fin.last_pos.ne'))) := by
      apply overSSet_isQuasiIso
      change IsQuasiIso (Q.map (SimplexCategory.δ (2 : Fin 3)).op
        (Q.map (coneRightMap (edge01 m)).op (F (Fin.last (m + 2)).castSucc _)))
      rw [← Functor.map_comp_apply, ← op_comp]
      let jb : Fin (m + 3) := Fin.last (m + 2)
      have he1 : SimplexCategory.δ (2 : Fin 3) ≫ coneRightMap (edge01 m) =
          edge01 m ≫ SimplexCategory.δ jb := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
        fin_cases t
        · change (if h : 0 < m + 2 then 0 else m + 2) = (jb.succAbove 0).val
          rw [dif_pos (by omega), Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
        · change (if h : 1 < m + 2 then 1 else m + 2) = (jb.succAbove 1).val
          rw [dif_pos (by omega), Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
      have he2 : edge01 m ≫ SimplexCategory.δ jb = edge01 (m + 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
        fin_cases t
        · change (jb.succAbove 0).val = 0
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
        · change (jb.succAbove 1).val = 1
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
      have hcmp := (hcompat jb jb (le_refl jb)
        (Fin.castSucc_ne_zero_iff.mpr (Fin.last_pos.ne'))
        (Fin.succ_ne_zero jb)).symm
      rw [he1, op_comp, Functor.map_comp_apply]
      change IsQuasiIso (Q.map (edge01 m).op (Q.δ jb (F jb.castSucc _)))
      rw [hcmp]
      change IsQuasiIso (Q.map (edge01 m).op (Q.map (SimplexCategory.δ jb).op _))
      rw [← Functor.map_comp_apply, ← op_comp, he2]
      exact hiso
    obtain ⟨w', hpw', hw'⟩ := rightFib_special_left m (overProj_isRightFibration Q z)
      F' hcompat' hiso' (F (Fin.last (m + 3)) (Fin.last_pos.ne')) (fun j hj => by
        change Q.map (inclBase ⦋m + 1⦌).op (F j.castSucc _) = Q.δ j (F (Fin.last (m + 3)) _)
        rw [inclBase_mk]
        exact (hcompat j (Fin.last (m + 2)) (Fin.le_last j)
          (Fin.castSucc_ne_zero_iff.mpr hj) (Fin.succ_ne_zero _)).symm)
    refine ⟨w'.1, fun j hj => ?_⟩
    by_cases hjl : j = Fin.last (m + 3)
    · subst hjl
      change Q.map (inclBase ⦋m + 2⦌).op w'.1 = _ at hpw'
      rw [inclBase_mk] at hpw'; exact hpw'
    · let j₀ : Fin (m + 3) :=
        ⟨j.val, by have := j.isLt; have : j.val ≠ m + 3 := fun e => hjl (Fin.ext e); omega⟩
      have hj₀ : j₀ ≠ 0 := fun e => hj (Fin.ext (show j.val = 0 from congrArg Fin.val e))
      have hjeq : j = j₀.castSucc := Fin.ext rfl
      rw [show Q.δ j w'.1 = Q.δ j₀.castSucc w'.1 by rw [hjeq],
        show F j hj = F j₀.castSucc (hjeq ▸ hj) by congr 1]
      have h := congrArg Subtype.val (hw' j₀ hj₀)
      change Q.map (coneRightMap (SimplexCategory.δ j₀)).op w'.1 = _ at h
      rw [coneRightMap_δ] at h; exact h

end M12

namespace M1B
open M12
lemma dd {X : SSet.{0}} {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) (j' : Fin (n + 2))
    (i' : Fin (n + 3)) (hij : i.val ≤ j'.val) (hj : j'.val + 1 = j.val) (hi : i'.val = i.val)
    (x : X _⦋n + 2⦌) : X.δ i (X.δ j x) = X.δ j' (X.δ i' x) := by
  rw [show j = j'.succ from Fin.ext hj.symm, show i' = i.castSucc from Fin.ext hi]
  change (X.map (SimplexCategory.δ j'.succ).op ≫ X.map (SimplexCategory.δ i).op) x =
    (X.map (SimplexCategory.δ i.castSucc).op ≫ X.map (SimplexCategory.δ j').op) x
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp,
    SimplexCategory.δ_comp_δ (Fin.le_def.mpr hij)]

lemma d0_s00 {Z : SSet.{0}} (z : Z _⦋0⦌) : Z.δ 0 (Z.σ 0 z) = z := by
  change (Z.map (SimplexCategory.σ 0).op ≫ Z.map (SimplexCategory.δ (0 : Fin 1).castSucc).op) z = z
  rw [← Z.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, Z.map_id]; rfl
lemma d1_s00 {Z : SSet.{0}} (z : Z _⦋0⦌) : Z.δ 1 (Z.σ 0 z) = z := by
  change (Z.map (SimplexCategory.σ 0).op ≫ Z.map (SimplexCategory.δ (0 : Fin 1).succ).op) z = z
  rw [← Z.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, Z.map_id]; rfl
lemma d0_s01 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 0 (Z.σ 0 z) = z := by
  change (Z.map (SimplexCategory.σ 0).op ≫ Z.map (SimplexCategory.δ (0 : Fin 2).castSucc).op) z = z
  rw [← Z.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, Z.map_id]; rfl
lemma d1_s01 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 1 (Z.σ 0 z) = z := by
  change (Z.map (SimplexCategory.σ 0).op ≫ Z.map (SimplexCategory.δ (0 : Fin 2).succ).op) z = z
  rw [← Z.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, Z.map_id]; rfl
lemma d2_s01 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 2 (Z.σ 0 z) = Z.σ 0 (Z.δ 1 z) := by
  change (Z.map (SimplexCategory.σ (0 : Fin 1).castSucc).op ≫
    Z.map (SimplexCategory.δ (1 : Fin 2).succ).op) z = _
  rw [← Z.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_gt (Fin.lt_def.mpr (by simp)),
    op_comp, Z.map_comp]; rfl
lemma d0_s11 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 0 (Z.σ 1 z) = Z.σ 0 (Z.δ 0 z) := by
  change (Z.map (SimplexCategory.σ (0 : Fin 1).succ).op ≫
    Z.map (SimplexCategory.δ (0 : Fin 2).castSucc).op) z = _
  rw [← Z.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_le (le_refl 0),
    op_comp, Z.map_comp]; rfl
lemma d1_s11 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 1 (Z.σ 1 z) = z := by
  change (Z.map (SimplexCategory.σ 1).op ≫ Z.map (SimplexCategory.δ (1 : Fin 2).castSucc).op) z = z
  rw [← Z.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, Z.map_id]; rfl
lemma d2_s11 {Z : SSet.{0}} (z : Z _⦋1⦌) : Z.δ 2 (Z.σ 1 z) = z := by
  change (Z.map (SimplexCategory.σ 1).op ≫ Z.map (SimplexCategory.δ (1 : Fin 2).succ).op) z = z
  rw [← Z.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, Z.map_id]; rfl

structure QEdge (Q : SSet.{0}) (x y : Q _⦋0⦌) where
  val : Q _⦋1⦌
  src : Q.δ 1 val = x
  tgt : Q.δ 0 val = y

def qEdgeId {Q : SSet.{0}} (x : Q _⦋0⦌) : QEdge Q x x :=
  ⟨Q.σ 0 x, d1_s00 x, d0_s00 x⟩

def HomotL {Q : SSet.{0}} {x y : Q _⦋0⦌} (f g : QEdge Q x y) : Prop :=
  ∃ τ : Q _⦋2⦌, Q.δ 2 τ = f.val ∧ Q.δ 1 τ = g.val ∧ Q.δ 0 τ = Q.σ 0 y

def QComp {Q : SSet.{0}} {x y z : Q _⦋0⦌}
    (f : QEdge Q x y) (g : QEdge Q y z) (h : QEdge Q x z) : Prop :=
  ∃ σ : Q _⦋2⦌, Q.δ 2 σ = f.val ∧ Q.δ 0 σ = g.val ∧ Q.δ 1 σ = h.val

structure InnerFills (Q : SSet.{0}) : Prop where
  f21 : ∀ (f0 f2 : Q _⦋1⦌), Q.δ 0 f2 = Q.δ 1 f0 → ∃ w : Q _⦋2⦌, Q.δ 0 w = f0 ∧ Q.δ 2 w = f2
  f31 : ∀ (f0 f2 f3 : Q _⦋2⦌), Q.δ 0 f2 = Q.δ 1 f0 → Q.δ 0 f3 = Q.δ 2 f0 → Q.δ 2 f3 = Q.δ 2 f2 →
    ∃ w : Q _⦋3⦌, Q.δ 0 w = f0 ∧ Q.δ 2 w = f2 ∧ Q.δ 3 w = f3
  f32 : ∀ (f0 f1 f3 : Q _⦋2⦌), Q.δ 0 f1 = Q.δ 0 f0 → Q.δ 0 f3 = Q.δ 2 f0 → Q.δ 1 f3 = Q.δ 2 f1 →
    ∃ w : Q _⦋3⦌, Q.δ 0 w = f0 ∧ Q.δ 1 w = f1 ∧ Q.δ 3 w = f3

lemma homotL_equiv {Q : SSet.{0}} (hQ : InnerFills Q) (x y : Q _⦋0⦌) :
    Equivalence (HomotL (Q := Q) (x := x) (y := y)) where
  refl f := ⟨Q.σ 1 f.val, d2_s11 _, d1_s11 _, by rw [d0_s11, f.tgt]⟩
  symm := fun {f g} ⟨τ, h2, h1, h0⟩ => by
    obtain ⟨w, hw0, hw2, hw3⟩ := hQ.f31 (Q.σ 0 (Q.σ 0 y)) (Q.σ 1 f.val) τ
      (by rw [d0_s11, f.tgt, d1_s01])
      (by rw [h0, d2_s01, d1_s00])
      (by rw [h2, d2_s11])
    refine ⟨Q.δ 1 w, ?_, ?_, ?_⟩
    · rw [← dd 1 3 2 1 (by simp) rfl rfl w, hw3, h1]
    · rw [← dd 1 2 1 1 (by simp) rfl rfl w, hw2, d1_s11]
    · rw [dd 0 1 0 0 (by simp) rfl rfl w, hw0, d0_s01]
  trans := fun {f g h} ⟨τ₁, h12, h11, h10⟩ ⟨τ₂, h22, h21, h20⟩ => by
    obtain ⟨w, hw0, hw1, hw3⟩ := hQ.f32 (Q.σ 0 (Q.σ 0 y)) τ₂ τ₁
      (by rw [h20, d0_s01]) (by rw [h10, d2_s01, d1_s00]) (by rw [h11, h22])
    refine ⟨Q.δ 2 w, ?_, ?_, ?_⟩
    · rw [← dd 2 3 2 2 (by simp) rfl rfl w, hw3, h12]
    · rw [dd 1 2 1 1 (by simp) rfl rfl w, hw1, h21]
    · rw [dd 0 2 1 0 (by simp) rfl rfl w, hw0, d1_s01]

def qEdgeSetoid {Q : SSet.{0}} (hQ : InnerFills Q) (x y : Q _⦋0⦌) : Setoid (QEdge Q x y) :=
  ⟨HomotL, homotL_equiv hQ x y⟩

lemma qComp_exists {Q : SSet.{0}} (hQ : InnerFills Q) {x y z : Q _⦋0⦌}
    (f : QEdge Q x y) (g : QEdge Q y z) : ∃ h : QEdge Q x z, QComp f g h := by
  obtain ⟨σ, h0, h2⟩ := hQ.f21 g.val f.val (f.tgt.trans g.src.symm)
  refine ⟨⟨Q.δ 1 σ, ?_, ?_⟩, σ, h2, h0, rfl⟩
  · rw [← dd 1 2 1 1 (by simp) rfl rfl σ, h2]; exact f.src
  · rw [dd 0 1 0 0 (by simp) rfl rfl σ, h0]; exact g.tgt

lemma qComp_congr {Q : SSet.{0}} (hQ : InnerFills Q) {x y z : Q _⦋0⦌}
    {f₁ f₂ : QEdge Q x y} {g₁ g₂ : QEdge Q y z} {h₁ h₂ : QEdge Q x z}
    (hf : HomotL f₁ f₂) (hg : HomotL g₁ g₂)
    (hc₁ : QComp f₁ g₁ h₁) (hc₂ : QComp f₂ g₂ h₂) : HomotL h₁ h₂ := by
  obtain ⟨τf, htf2, htf1, htf0⟩ := hf
  obtain ⟨τg, htg2, htg1, htg0⟩ := hg
  obtain ⟨σ₁, hs12, hs10, hs11⟩ := hc₁
  obtain ⟨σ₂, hs22, hs20, hs21⟩ := hc₂
  -- Step 1: replace `f₁` with `f₂` in `σ₁` keeping `g₁, h₁`
  obtain ⟨w₁, hw10, hw12, hw13⟩ := hQ.f31 (Q.σ 0 g₁.val) σ₁ τf
    (by rw [hs10, d1_s01]) (by rw [htf0, d2_s01, g₁.src]) (by rw [htf2, hs12])
  have hs1'2 : Q.δ 2 (Q.δ 1 w₁) = f₂.val := by
    rw [← dd 1 3 2 1 (by simp) rfl rfl w₁, hw13, htf1]
  have hs1'0 : Q.δ 0 (Q.δ 1 w₁) = g₁.val := by
    rw [dd 0 1 0 0 (by simp) rfl rfl w₁, hw10, d0_s01]
  have hs1'1 : Q.δ 1 (Q.δ 1 w₁) = h₁.val := by
    rw [← dd 1 2 1 1 (by simp) rfl rfl w₁, hw12, hs11]
  -- Step 2: compare `(f₂, g₁, h₁)` and `(f₂, g₂, h₂)` via `τg`
  obtain ⟨w₂, hw20, hw22, hw23⟩ := hQ.f31 τg σ₂ (Q.δ 1 w₁)
    (by rw [hs20, htg1]) (by rw [hs1'0, htg2]) (by rw [hs1'2, hs22])
  refine ⟨Q.δ 1 w₂, ?_, ?_, ?_⟩
  · rw [← dd 1 3 2 1 (by simp) rfl rfl w₂, hw23, hs1'1]
  · rw [← dd 1 2 1 1 (by simp) rfl rfl w₂, hw22, hs21]
  · rw [dd 0 1 0 0 (by simp) rfl rfl w₂, hw20, htg0]

structure BVHoCat (Q : SSet.{0}) (hQ : InnerFills Q) where
  pt : Q _⦋0⦌

noncomputable instance bvHoCatCategory {Q : SSet.{0}} (hQ : InnerFills Q) :
    SmallCategory (BVHoCat Q hQ) where
  Hom a b := Quotient (qEdgeSetoid hQ a.pt b.pt)
  id a := Quotient.mk _ (qEdgeId a.pt)
  comp {a b c} := Quotient.lift₂
    (fun f g => Quotient.mk (qEdgeSetoid hQ a.pt c.pt) (Classical.choose (qComp_exists hQ f g)))
    (fun f₁ g₁ f₂ g₂ hf hg => Quotient.sound (qComp_congr hQ hf hg
      (Classical.choose_spec (qComp_exists hQ f₁ g₁))
      (Classical.choose_spec (qComp_exists hQ f₂ g₂))))
  id_comp {a b} := Quotient.ind fun g => Quotient.sound
    (qComp_congr hQ ((homotL_equiv hQ _ _).refl _) ((homotL_equiv hQ _ _).refl _)
      (Classical.choose_spec (qComp_exists hQ (qEdgeId a.pt) g))
      ⟨Q.σ 0 g.val, by rw [d2_s01, g.src]; rfl, d0_s01 _, d1_s01 _⟩)
  comp_id {a b} := Quotient.ind fun f => Quotient.sound
    (qComp_congr hQ ((homotL_equiv hQ _ _).refl _) ((homotL_equiv hQ _ _).refl _)
      (Classical.choose_spec (qComp_exists hQ f (qEdgeId b.pt)))
      ⟨Q.σ 1 f.val, d2_s11 _, by rw [d0_s11, f.tgt]; rfl, d1_s11 _⟩)
  assoc {a b c d} := Quotient.ind fun f => Quotient.ind fun g => Quotient.ind fun h => by
    let fg := Classical.choose (qComp_exists hQ f g)
    obtain ⟨σ_fg, hfg2, hfg0, hfg1⟩ := Classical.choose_spec (qComp_exists hQ f g)
    let gh := Classical.choose (qComp_exists hQ g h)
    obtain ⟨σ_gh, hgh2, hgh0, hgh1⟩ := Classical.choose_spec (qComp_exists hQ g h)
    let u := Classical.choose (qComp_exists hQ fg h)
    obtain ⟨σ_u, hu2, hu0, hu1⟩ := Classical.choose_spec (qComp_exists hQ fg h)
    obtain ⟨w, hw0, hw1, hw3⟩ := hQ.f32 σ_gh σ_u σ_fg
      (by rw [hu0, hgh0]) (by rw [hfg0, hgh2]) (by rw [hfg1, hu2])
    have hcomp_r : QComp f gh u := ⟨Q.δ 2 w,
      by rw [← dd 2 3 2 2 (by simp) rfl rfl w, hw3, hfg2],
      by rw [dd 0 2 1 0 (by simp) rfl rfl w, hw0, hgh1],
      by rw [dd 1 2 1 1 (by simp) rfl rfl w, hw1, hu1]⟩
    exact Quotient.sound (qComp_congr hQ ((homotL_equiv hQ _ _).refl _)
      ((homotL_equiv hQ _ _).refl _)
      hcomp_r (Classical.choose_spec (qComp_exists hQ f gh)))

lemma qComp_homotL_id {Q : SSet.{0}} (hQ : InnerFills Q) {x y : Q _⦋0⦌}
    (f : QEdge Q x y) (g : QEdge Q y x) (h : QEdge Q x x)
    (hc : QComp f g h) (hh : HomotL h (qEdgeId x)) :
    ∃ α : Q _⦋2⦌, Q.δ 2 α = f.val ∧ Q.δ 0 α = g.val ∧ Q.δ 1 α = Q.σ 0 x := by
  obtain ⟨σ, hs2, hs0, hs1⟩ := hc
  obtain ⟨τ, ht2, ht1, ht0⟩ := hh
  obtain ⟨w, hw0, hw1, hw3⟩ := hQ.f32 (Q.σ 1 g.val) τ σ
    (by rw [ht0, d0_s11, g.tgt]) (by rw [hs0, d2_s11]) (by rw [hs1, ht2])
  refine ⟨Q.δ 2 w, ?_, ?_, ?_⟩
  · rw [← dd 2 3 2 2 (by simp) rfl rfl w, hw3, hs2]
  · rw [dd 0 2 1 0 (by simp) rfl rfl w, hw0, d1_s11]
  · rw [dd 1 2 1 1 (by simp) rfl rfl w, hw1, ht1]; rfl

noncomputable def hoToBV {Q : SSet.{0}} (hQ : InnerFills Q) :
    hoFunctor.obj Q ⥤ BVHoCat Q hQ :=
  Truncated.HomotopyCategory.lift
    (V := (truncation 2).obj Q)
    (fun x => ⟨x⟩)
    (fun e => Quotient.mk (qEdgeSetoid hQ _ _) ⟨e.edge, e.src_eq, e.tgt_eq⟩)
    (fun _ => rfl)
    (fun {_ _ _ e₀₁ e₁₂ _} cs => Quotient.sound
      (qComp_congr hQ ((homotL_equiv hQ _ _).refl _) ((homotL_equiv hQ _ _).refl _)
        (Classical.choose_spec (qComp_exists hQ
          ⟨e₀₁.edge, e₀₁.src_eq, e₀₁.tgt_eq⟩ ⟨e₁₂.edge, e₁₂.src_eq, e₁₂.tgt_eq⟩))
        ⟨cs.simplex, cs.d₂, cs.d₀, cs.d₁⟩))

def hoObj {Q : SSet.{0}} (x : Q _⦋0⦌) : hoFunctor.obj Q :=
  (CategoryTheory.Quotient.functor (OneTruncation₂.HoRel₂ ((truncation 2).obj Q))).obj
    ((Cat.FreeRefl.quotientFunctor (OneTruncation₂ ((truncation 2).obj Q))).obj x)

def hoHom {Q : SSet.{0}} {x y : Q _⦋0⦌} (f : Q _⦋1⦌)
    (hx : Q.δ 1 f = x) (hy : Q.δ 0 f = y) : hoObj x ⟶ hoObj y :=
  (CategoryTheory.Quotient.functor (OneTruncation₂.HoRel₂ ((truncation 2).obj Q))).map
    ((Cat.FreeRefl.quotientFunctor (OneTruncation₂ ((truncation 2).obj Q))).map
      (Quiver.Hom.toPath (Truncated.Edge.mk (X := (truncation 2).obj Q) f hx hy)))

lemma hoHom_id {Q : SSet.{0}} (x : Q _⦋0⦌) :
    hoHom (Q.σ 0 x) (d1_s00 x) (d0_s00 x) = 𝟙 (hoObj x) := by
  have he : Truncated.Edge.mk (X := (truncation 2).obj Q) (Q.σ 0 x) (d1_s00 x) (d0_s00 x) =
      Truncated.Edge.id (X := (truncation 2).obj Q) x := rfl
  let qQ := CategoryTheory.Quotient.functor (OneTruncation₂.HoRel₂ ((truncation 2).obj Q))
  let frQ := Cat.FreeRefl.quotientFunctor (OneTruncation₂ ((truncation 2).obj Q))
  have h1 : frQ.map (Quiver.Hom.toPath (Truncated.Edge.id (X := (truncation 2).obj Q) x)) =
      𝟙 (frQ.obj (show Paths (OneTruncation₂ ((truncation 2).obj Q)) from x)) :=
    CategoryTheory.Quotient.sound (Cat.FreeReflRel _) ⟨⟩
  exact (congrArg (fun e => qQ.map (frQ.map (Quiver.Hom.toPath e))) he).trans
    ((congrArg qQ.map h1).trans (qQ.map_id _))

lemma hoHom_comp {Q : SSet.{0}} {x y z : Q _⦋0⦌}
    {f g h : Q _⦋1⦌} (hfx : Q.δ 1 f = x) (hfy : Q.δ 0 f = y)
    (hgy : Q.δ 1 g = y) (hgz : Q.δ 0 g = z) (hhx : Q.δ 1 h = x) (hhz : Q.δ 0 h = z)
    (σ : Q _⦋2⦌) (h2 : Q.δ 2 σ = f) (h0 : Q.δ 0 σ = g) (h1 : Q.δ 1 σ = h) :
    hoHom f hfx hfy ≫ hoHom g hgy hgz = hoHom h hhx hhz := by
  let ef : Truncated.Edge (X := (truncation 2).obj Q) x y := ⟨f, hfx, hfy⟩
  let eg : Truncated.Edge (X := (truncation 2).obj Q) y z := ⟨g, hgy, hgz⟩
  let eh : Truncated.Edge (X := (truncation 2).obj Q) x z := ⟨h, hhx, hhz⟩
  let cs : ef.CompStruct eg eh := ⟨σ, h2, h0, h1⟩
  let qQ := CategoryTheory.Quotient.functor (OneTruncation₂.HoRel₂ ((truncation 2).obj Q))
  let frQ := Cat.FreeRefl.quotientFunctor (OneTruncation₂ ((truncation 2).obj Q))
  exact (qQ.map_comp _ _).symm.trans
    ((congrArg qQ.map (frQ.map_comp (Quiver.Hom.toPath ef) (Quiver.Hom.toPath eg)).symm).trans
      (CategoryTheory.Quotient.sound (OneTruncation₂.HoRel₂ ((truncation 2).obj Q)) ⟨cs⟩))

lemma hoToBV_obj {Q : SSet.{0}} (hQ : InnerFills Q) (x : Q _⦋0⦌) :
    (hoToBV hQ).obj (hoObj x) = ⟨x⟩ := rfl

lemma hoToBV_map_hoHom {Q : SSet.{0}} (hQ : InnerFills Q) {x y : Q _⦋0⦌}
    (f : Q _⦋1⦌) (hx : Q.δ 1 f = x) (hy : Q.δ 0 f = y) :
    (hoToBV hQ).map (hoHom f hx hy) =
      (Quotient.mk (qEdgeSetoid hQ x y) ⟨f, hx, hy⟩ :
        (⟨x⟩ : BVHoCat Q hQ) ⟶ ⟨y⟩) := by
  change 𝟙 (⟨x⟩ : BVHoCat Q hQ) ≫ Quotient.mk (qEdgeSetoid hQ x y) ⟨f, hx, hy⟩ =
    Quotient.mk (qEdgeSetoid hQ x y) ⟨f, hx, hy⟩
  exact Category.id_comp _

lemma isIso_hoHom_iff_isQuasiIso {Q : SSet.{0}} (hQ : InnerFills Q) {x y : Q _⦋0⦌}
    (f : Q _⦋1⦌) (hx : Q.δ 1 f = x) (hy : Q.δ 0 f = y) :
    IsIso (hoHom f hx hy) ↔ IsQuasiIso f := by
  constructor
  · intro hiso
    have hbv0 : IsIso ((hoToBV hQ).map (hoHom f hx hy)) :=
      Functor.map_isIso (hoToBV hQ) (hoHom f hx hy)
    have hbv : @IsIso (BVHoCat Q hQ) _ ⟨x⟩ ⟨y⟩
        (Quotient.mk (qEdgeSetoid hQ x y) ⟨f, hx, hy⟩) := by
      rw [← hoToBV_map_hoHom hQ f hx hy]; exact hbv0
    obtain ⟨ginv, hfg, hgf⟩ := hbv.out
    obtain ⟨ge, rfl⟩ := Quotient.exists_rep ginv
    have hfg' : HomotL (Classical.choose (qComp_exists hQ ⟨f, hx, hy⟩ ge)) (qEdgeId x) :=
      Quotient.exact hfg
    have hgf' : HomotL (Classical.choose (qComp_exists hQ ge ⟨f, hx, hy⟩)) (qEdgeId y) :=
      Quotient.exact hgf
    obtain ⟨α, hα2, hα0, hα1⟩ := qComp_homotL_id hQ ⟨f, hx, hy⟩ ge _
      (Classical.choose_spec (qComp_exists hQ ⟨f, hx, hy⟩ ge)) hfg'
    obtain ⟨β, hβ2, hβ0, hβ1⟩ := qComp_homotL_id hQ ge ⟨f, hx, hy⟩ _
      (Classical.choose_spec (qComp_exists hQ ge ⟨f, hx, hy⟩)) hgf'
    exact ⟨ge.val, α, β, hα2, hα0, hx.symm ▸ hα1, hβ2, hβ0, hy.symm ▸ hβ1⟩
  · rintro ⟨g, α, β, hα2, hα0, hα1, hβ2, hβ0, hβ1⟩
    have hgy : Q.δ 1 g = y := by
      rw [← hβ2, dd 1 2 1 1 (by simp) rfl rfl β, hβ1, d1_s00, hy]
    have hgx : Q.δ 0 g = x := by
      rw [← hα0, ← dd 0 1 0 0 (by simp) rfl rfl α, hα1, d0_s00, hx]
    refine ⟨⟨hoHom g hgy hgx, ?_, ?_⟩⟩
    · rw [hoHom_comp hx hy hgy hgx (d1_s00 x) (d0_s00 x) α hα2 hα0 (hx ▸ hα1), hoHom_id]
    · rw [hoHom_comp hgy hgx hx hy (d1_s00 y) (d0_s00 y) β hβ2 hβ0 (hy ▸ hβ1), hoHom_id]

lemma isQuasiIso_id {Q : SSet.{0}} (x : Q _⦋0⦌) : IsQuasiIso (Q.σ 0 x) :=
  ⟨Q.σ 0 x, Q.σ 0 (Q.σ 0 x), Q.σ 0 (Q.σ 0 x),
    by rw [d2_s01, d1_s00], d0_s01 _, by rw [d1_s01, d1_s00],
    by rw [d2_s01, d1_s00], d0_s01 _, by rw [d1_s01, d0_s00]⟩

lemma isQuasiIso_two_of_three {Q : SSet.{0}} (hQ : InnerFills Q) (σ : Q _⦋2⦌) :
    (IsQuasiIso (Q.δ 2 σ) → IsQuasiIso (Q.δ 0 σ) → IsQuasiIso (Q.δ 1 σ)) ∧
    (IsQuasiIso (Q.δ 2 σ) → IsQuasiIso (Q.δ 1 σ) → IsQuasiIso (Q.δ 0 σ)) ∧
    (IsQuasiIso (Q.δ 0 σ) → IsQuasiIso (Q.δ 1 σ) → IsQuasiIso (Q.δ 2 σ)) := by
  let f := Q.δ 2 σ; let g := Q.δ 0 σ; let h := Q.δ 1 σ
  let x := Q.δ 1 f; let y := Q.δ 0 f; let z := Q.δ 0 g
  have hgy : Q.δ 1 g = y := (dd 0 2 1 0 (by simp) rfl rfl σ).symm
  have hhx : Q.δ 1 h = x := (dd 1 2 1 1 (by simp) rfl rfl σ).symm
  have hhz : Q.δ 0 h = z := dd 0 1 0 0 (by simp) rfl rfl σ
  have hcomp : hoHom f rfl rfl ≫ hoHom g hgy rfl = hoHom h hhx hhz :=
    hoHom_comp rfl rfl hgy rfl hhx hhz σ rfl rfl rfl
  refine ⟨fun hf hg => ?_, fun hf hh => ?_, fun hg hh => ?_⟩
  · have := (isIso_hoHom_iff_isQuasiIso hQ f rfl rfl).mpr hf
    have := (isIso_hoHom_iff_isQuasiIso hQ g hgy rfl).mpr hg
    exact (isIso_hoHom_iff_isQuasiIso hQ h hhx hhz).mp (hcomp ▸ inferInstance)
  · have := (isIso_hoHom_iff_isQuasiIso hQ f rfl rfl).mpr hf
    have : IsIso (hoHom f rfl rfl ≫ hoHom g hgy rfl) :=
      hcomp.symm ▸ (isIso_hoHom_iff_isQuasiIso hQ h hhx hhz).mpr hh
    exact (isIso_hoHom_iff_isQuasiIso hQ g hgy rfl).mp (IsIso.of_isIso_comp_left (hoHom f rfl rfl) _)
  · have := (isIso_hoHom_iff_isQuasiIso hQ g hgy rfl).mpr hg
    have : IsIso (hoHom f rfl rfl ≫ hoHom g hgy rfl) :=
      hcomp.symm ▸ (isIso_hoHom_iff_isQuasiIso hQ h hhx hhz).mpr hh
    exact (isIso_hoHom_iff_isQuasiIso hQ f rfl rfl).mp (IsIso.of_isIso_comp_right _ (hoHom g hgy rfl))

lemma isIso_hoFunctor_map_hoHom {A B : SSet.{0}} (φ : A ⟶ B) {x y : A _⦋0⦌}
    (f : A _⦋1⦌) (hx : A.δ 1 f = x) (hy : A.δ 0 f = y) :
    IsIso ((hoFunctor.map φ).toFunctor.map (hoHom f hx hy)) ↔
      IsIso (hoHom (φ.app (Opposite.op ⦋1⦌) f)
        ((NatTrans.naturality_apply φ (SimplexCategory.δ 1).op f).symm.trans (congrArg _ hx))
        ((NatTrans.naturality_apply φ (SimplexCategory.δ 0).op f).symm.trans (congrArg _ hy))) := by
  have heq : (hoFunctor.map φ).toFunctor.map (hoHom f hx hy) =
      hoHom (φ.app (Opposite.op ⦋1⦌) f)
        ((NatTrans.naturality_apply φ (SimplexCategory.δ 1).op f).symm.trans (congrArg _ hx))
        ((NatTrans.naturality_apply φ (SimplexCategory.δ 0).op f).symm.trans (congrArg _ hy)) := by
    let eB := Truncated.Edge.mk (X := (truncation 2).obj B) (φ.app (Opposite.op ⦋1⦌) f)
      ((NatTrans.naturality_apply φ (SimplexCategory.δ 1).op f).symm.trans (congrArg _ hx))
      ((NatTrans.naturality_apply φ (SimplexCategory.δ 0).op f).symm.trans (congrArg _ hy))
    let qB := CategoryTheory.Quotient.functor (OneTruncation₂.HoRel₂ ((truncation 2).obj B))
    let frB := Cat.FreeRefl.quotientFunctor (OneTruncation₂ ((truncation 2).obj B))
    change 𝟙 _ ≫ qB.map (frB.map (Quiver.Hom.toPath eB)) =
      qB.map (frB.map (Quiver.Hom.toPath eB))
    exact Category.id_comp _
  exact ⟨fun h => heq ▸ h, fun h => heq.symm ▸ h⟩

lemma isIso_nerve_inverts_iff {C : Type} [SmallCategory C] {E : SSet.{0}} (hE : InnerFills E)
    (φ : nerve C ⟶ E) {X Y : C} (w : X ⟶ Y) :
    IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
      hoFunctor.map φ).toFunctor.map w) ↔
      IsQuasiIso (φ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ w)) := by
  -- Reduce to `Fin 2` by naturality of `nerveFunctorCompHoFunctorIso.inv`!
  let Fw : Fin 2 ⥤ C :=
    { obj := fun i => if i.val = 0 then X else Y
      map := fun {i j} h =>
        if hi : i.val = 0 then
          if hj : j.val = 0 then eqToHom (by rw [if_pos hi, if_pos hj])
          else eqToHom (if_pos hi) ≫ w ≫ eqToHom (if_neg hj).symm
        else eqToHom (by
          have hle : i.val ≤ j.val := leOfHom h
          rw [if_neg hi, if_neg (show j.val ≠ 0 by omega)])
      map_id := fun i => by split_ifs <;> simp
      map_comp := fun {i j k} f g => by
        have hij : i.val ≤ j.val := leOfHom f
        have hjk : j.val ≤ k.val := leOfHom g
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> by_cases hk : k.val = 0 <;>
          simp [hi, hj, hk] <;> omega }
  let arr : (0 : Fin 2) ⟶ 1 := homOfLE (by simp)
  let ψ : nerve (Fin 2) ⟶ E := nerveFunctor.map Fw.toCatHom ≫ φ
  have hnat_cat : Fw.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) =
      nerveFunctorCompHoFunctorIso.inv.app (Cat.of (Fin 2)) ≫
        hoFunctor.map (nerveFunctor.map Fw.toCatHom) := by
    change (𝟭 Cat).map Fw.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) =
      nerveFunctorCompHoFunctorIso.inv.app (Cat.of (Fin 2)) ≫
        (nerveFunctor ⋙ hoFunctor).map Fw.toCatHom
    exact nerveFunctorCompHoFunctorIso.inv.naturality Fw.toCatHom
  have hred : IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
      hoFunctor.map φ).toFunctor.map w) ↔
      IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of (Fin 2)) ≫
        hoFunctor.map ψ).toFunctor.map arr) := by
    have hFw : Fw.map arr = w := by simp [Fw]
    have h1 : (nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
        hoFunctor.map φ).toFunctor.map w =
        (Fw.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
          hoFunctor.map φ).toFunctor.map arr := by rw [← hFw]; rfl
    have h2 : Fw.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫ hoFunctor.map φ =
        nerveFunctorCompHoFunctorIso.inv.app (Cat.of (Fin 2)) ≫ hoFunctor.map ψ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ hoFunctor.map φ) hnat_cat).trans
          ((Category.assoc _ _ _).trans
            (congrArg (nerveFunctorCompHoFunctorIso.inv.app (Cat.of (Fin 2)) ≫ ·)
              (hoFunctor.map_comp (nerveFunctor.map Fw.toCatHom) φ).symm)))
    rw [h1]
    exact (congrArg (fun K : Cat.of (Fin 2) ⟶ hoFunctor.obj E => IsIso (K.toFunctor.map arr))
      h2).to_iff
  have hmk1 : ψ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ arr) =
      φ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ w) := by
    change φ.app (Opposite.op ⦋1⦌)
      ((nerveFunctor.map Fw.toCatHom).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ arr)) = _
    congr 1
    refine ComposableArrows.ext₁ rfl rfl ?_
    change Fw.map arr = eqToHom rfl ≫ w ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    simp [Fw]
  rw [hred, ← hmk1]
  -- Now in `Fin 2`, `arr : 0 ⟶ 1` is the UNIQUE non-isomorphism!
  let eIso : (hoFunctor.obj (nerve (Fin 2)) : Type) ≌ Fin 2 :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (Fin 2)))
  let eArr := hoHom (Q := nerve (Fin 2)) (ComposableArrows.mk₁ arr)
    (show (nerve (Fin 2)).δ 1 (ComposableArrows.mk₁ arr) = ComposableArrows.mk₀ 0 from
      ComposableArrows.ext₀ rfl)
    (show (nerve (Fin 2)).δ 0 (ComposableArrows.mk₁ arr) = ComposableArrows.mk₀ 1 from
      ComposableArrows.ext₀ rfl)
  have hnot_iso : ¬ IsIso (eIso.functor.map eArr) := by
    intro hiso
    have hArr : IsIso eArr := isIso_of_fully_faithful eIso.functor eArr
    let hN : InnerFills (nerve (Fin 2)) :=
      { f21 := fun f0 f2 h => ⟨ComposableArrows.mk₂ f2.hom
            (eqToHom (congrArg (fun c => c.obj 0) h) ≫ f0.hom),
          ComposableArrows.ext₁ (congrArg (fun c => c.obj 0) h) rfl (Subsingleton.elim _ _),
          ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)⟩
        f31 := fun f0 f2 f3 h02 h03 h23 =>
          ⟨ComposableArrows.mk₃ (f3.map (homOfLE (show (0 : Fin 3) ≤ 1 by simp)))
            (f3.map (homOfLE (show (1 : Fin 3) ≤ 2 by simp)))
            (eqToHom (congrArg (fun c => c.obj 1) h03) ≫
              f0.map (homOfLE (show (1 : Fin 3) ≤ 2 by simp))),
            ComposableArrows.ext₂ (congrArg (fun c => c.obj 0) h03) (congrArg (fun c => c.obj 1) h03)
              rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _),
            ComposableArrows.ext₂ (congrArg (fun c => c.obj 0) h23)
              (congrArg (fun c => c.obj 1) h23)
              (congrArg (fun c => c.obj 1) h02).symm (Subsingleton.elim _ _) (Subsingleton.elim _ _),
            ComposableArrows.ext₂ rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        f32 := fun f0 f1 f3 h01 h03 h13 =>
          ⟨ComposableArrows.mk₃ (f3.map (homOfLE (show (0 : Fin 3) ≤ 1 by simp)))
            (f3.map (homOfLE (show (1 : Fin 3) ≤ 2 by simp)))
            (eqToHom (congrArg (fun c => c.obj 1) h03) ≫
              f0.map (homOfLE (show (1 : Fin 3) ≤ 2 by simp))),
            ComposableArrows.ext₂ (congrArg (fun c => c.obj 0) h03) (congrArg (fun c => c.obj 1) h03)
              rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _),
            ComposableArrows.ext₂ (congrArg (fun c => c.obj 0) h13)
              (congrArg (fun c => c.obj 1) h13) (congrArg (fun c => c.obj 1) h01).symm
              (Subsingleton.elim _ _) (Subsingleton.elim _ _),
            ComposableArrows.ext₂ rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩ }
    obtain ⟨g, α, _, hα2, hα0, hα1, _, _, _⟩ :=
      (isIso_hoHom_iff_isQuasiIso hN (ComposableArrows.mk₁ arr) _ _).mp hArr
    have hg1 : g.obj 0 = 1 := by
      have := congrArg (fun c => c.obj 0) hα0
      have h2 := congrArg (fun c => c.obj 1) hα2
      exact this.symm.trans h2
    have hg0 : g.obj 1 = 0 := by
      have := congrArg (fun c => c.obj 1) hα0
      have h1 := congrArg (fun c => c.obj 1) hα1
      exact this.symm.trans h1
    have hle : (g.obj 0).val ≤ (g.obj 1).val := leOfHom g.hom
    rw [hg1, hg0] at hle; exact absurd hle (by simp)
  set a := eIso.functor.obj (hoObj (Q := nerve (Fin 2)) (ComposableArrows.mk₀ 0))
  set b := eIso.functor.obj (hoObj (Q := nerve (Fin 2)) (ComposableArrows.mk₀ 1))
  have hab : a = 0 ∧ b = 1 := by
    have hle : a.val ≤ b.val := leOfHom (eIso.functor.map eArr)
    have hne : a ≠ b := fun he => by
      have : eIso.functor.map eArr = eqToHom he := Subsingleton.elim _ _
      exact hnot_iso (this ▸ inferInstance)
    have ha2 : a.val < 2 := a.isLt; have hb2 : b.val < 2 := b.isLt
    have : a.val ≠ b.val := fun e => hne (Fin.ext e)
    exact ⟨Fin.ext (show a.val = 0 by omega), Fin.ext (show b.val = 1 by omega)⟩
  have hw_eq : arr = eqToHom hab.1.symm ≫ eIso.functor.map eArr ≫ eqToHom hab.2 :=
    Subsingleton.elim _ _
  have hiff1 : IsIso ((hoFunctor.map ψ).toFunctor.map (eIso.inverse.map arr)) ↔
      IsIso ((hoFunctor.map ψ).toFunctor.map (eIso.inverse.map (eIso.functor.map eArr))) := by
    rw [hw_eq, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    let a1 := (hoFunctor.map ψ).toFunctor.map (eIso.inverse.map (eqToHom hab.1.symm))
    let a2 := (hoFunctor.map ψ).toFunctor.map (eIso.inverse.map (eqToHom hab.2))
    let mid := (hoFunctor.map ψ).toFunctor.map (eIso.inverse.map (eIso.functor.map eArr))
    have : IsIso a1 := Functor.map_isIso _ _
    have : IsIso a2 := Functor.map_isIso _ _
    exact ⟨fun (_ : IsIso (a1 ≫ mid ≫ a2)) =>
      have : IsIso (mid ≫ a2) := IsIso.of_isIso_comp_left a1 (mid ≫ a2)
      IsIso.of_isIso_comp_right mid a2, fun (_ : IsIso mid) => inferInstance⟩
  have hnat := eIso.unitIso.hom.naturality eArr
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
  have hiff2 : IsIso ((hoFunctor.map ψ).toFunctor.map (eIso.inverse.map (eIso.functor.map eArr))) ↔
      IsIso ((hoFunctor.map ψ).toFunctor.map eArr) := by
    have hcomp_eq := congrArg (hoFunctor.map ψ).toFunctor.map hnat
    rw [Functor.map_comp, Functor.map_comp] at hcomp_eq
    let b1 := (hoFunctor.map ψ).toFunctor.map
      (eIso.unitIso.hom.app (hoObj (Q := nerve (Fin 2)) (ComposableArrows.mk₀ 0)))
    let b2 := (hoFunctor.map ψ).toFunctor.map
      (eIso.unitIso.hom.app (hoObj (Q := nerve (Fin 2)) (ComposableArrows.mk₀ 1)))
    have : IsIso b1 := Functor.map_isIso _ _
    have : IsIso b2 := Functor.map_isIso _ _
    exact ⟨fun _ =>
      have : IsIso ((hoFunctor.map ψ).toFunctor.map eArr ≫ b2) := hcomp_eq.symm ▸ inferInstance
      IsIso.of_isIso_comp_right _ b2,
     fun _ =>
      have : IsIso (b1 ≫
        (hoFunctor.map ψ).toFunctor.map (eIso.inverse.map (eIso.functor.map eArr))) :=
        hcomp_eq ▸ inferInstance
      IsIso.of_isIso_comp_left b1 _⟩
  exact hiff1.trans (hiff2.trans
    ((isIso_hoFunctor_map_hoHom ψ (ComposableArrows.mk₁ arr) _ _).trans
      (isIso_hoHom_iff_isQuasiIso hE _ _ _)))

end M1B

namespace M3
open M12
def SpecialLeftHornProp : Prop :=
  ∀ {Q : SSet.{0}} [Quasicategory Q] (m : ℕ)
    (F : ∀ j : Fin (m + 3), j ≠ 0 → Q _⦋m + 1⦌),
    (∀ (i j : Fin (m + 2)), i ≤ j →
      ∀ (hi : i.castSucc ≠ 0) (hj : j.succ ≠ 0),
        Q.δ i (F j.succ hj) = Q.δ j (F i.castSucc hi)) →
    IsQuasiIso (Q.map (edge01 m).op (F (Fin.last (m + 2)) (Fin.last_pos.ne'))) →
    ∃ w : Q _⦋m + 2⦌, ∀ (j : Fin (m + 3)) (hj : j ≠ 0), Q.δ j w = F j hj

def InnerHornProp : Prop :=
  ∀ {Q : SSet.{0}} [Quasicategory Q] {n : ℕ} (k : Fin (n + 3)),
    0 < k → k < Fin.last (n + 2) →
    ∀ (F : ∀ j : Fin (n + 3), j ≠ k → Q _⦋n + 1⦌),
    (∀ (i j : Fin (n + 2)), i ≤ j →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        Q.δ i (F j.succ hj) = Q.δ j (F i.castSucc hi)) →
    ∃ w : Q _⦋n + 2⦌, ∀ (j : Fin (n + 3)) (hj : j ≠ k), Q.δ j w = F j hj

/-! ### 1. Eilenberg-Zilber uniqueness & single horn-pair subcomplex attachment -/

def IsNonDeg {X : SSet.{0}} {r : ℕ} (y : X _⦋r⦌) : Prop :=
  ∀ ⦃q : ℕ⦄, q < r → ∀ (β : ⦋r⦌ ⟶ ⦋q⦌) (z : X _⦋q⦌), X.map β.op z ≠ y

lemma isNonDeg_zero {X : SSet.{0}} (y : X _⦋0⦌) : IsNonDeg y :=
  fun _ hq => absurd hq (Nat.not_lt_zero _)

def predAboveFin {r : ℕ} (j x : Fin (r + 2)) (hx : x ≠ j) : Fin (r + 1) :=
  if h : x.val < j.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by have : x.val < r + 2 := x.isLt; have : x.val ≠ j.val := fun e => hx (Fin.ext e); omega⟩

lemma succAbove_predAboveFin {r : ℕ} (j x : Fin (r + 2)) (hx : x ≠ j) :
    j.succAbove (predAboveFin j x hx) = x := by
  have hne : x.val ≠ j.val := fun e => hx (Fin.ext e)
  apply Fin.ext
  by_cases h1 : x.val < j.val
  · have hp : (predAboveFin j x hx).castSucc < j :=
      Fin.lt_def.mpr (by dsimp only [predAboveFin]; rw [dif_pos h1]; exact h1)
    rw [Fin.succAbove_of_castSucc_lt _ _ hp]; dsimp only [predAboveFin]; rw [dif_pos h1]; rfl
  · have hp : j ≤ (predAboveFin j x hx).castSucc := by
      simp only [predAboveFin, dif_neg h1, Fin.le_def, Fin.val_castSucc]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hp]
    simp only [predAboveFin, dif_neg h1, Fin.val_succ]; omega

def factorThroughδ {r : ℕ} {m : SimplexCategory} (α : m ⟶ ⦋r + 1⦌) (j : Fin (r + 2))
    (hj : ∀ t, α.toOrderHom t ≠ j) : m ⟶ ⦋r⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t => predAboveFin j (α.toOrderHom t) (hj t)
      monotone' := fun a b hab => by
        have hle : (α.toOrderHom a).val ≤ (α.toOrderHom b).val := α.toOrderHom.monotone hab
        have ha : (α.toOrderHom a).val ≠ j.val := fun e => hj a (Fin.ext e)
        have hb : (α.toOrderHom b).val ≠ j.val := fun e => hj b (Fin.ext e)
        rw [Fin.le_def]; dsimp only [predAboveFin]; split_ifs <;> dsimp <;> omega }

lemma factorThroughδ_comp {r : ℕ} {m : SimplexCategory} (α : m ⟶ ⦋r + 1⦌) (j : Fin (r + 2))
    (hj : ∀ t, α.toOrderHom t ≠ j) :
    factorThroughδ α j hj ≫ SimplexCategory.δ j = α := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
  exact succAbove_predAboveFin j (α.toOrderHom t) (hj t)

lemma isNonDeg_strictMono {X : SSet.{0}} {r : ℕ} {y : X _⦋r⦌} (hy : IsNonDeg y)
    {r' : ℕ} (β : ⦋r⦌ ⟶ ⦋r'⦌) (z : X _⦋r'⦌) (hz : X.map β.op z = y) :
    StrictMono β.toOrderHom := by
  intro a b hab
  apply lt_of_le_of_ne (β.toOrderHom.monotone (le_of_lt hab))
  intro heq
  cases r with
  | zero =>
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    have : a.val < b.val := hab
    omega
  | succ s =>
    have ha : a.val < s + 1 := by have : b.val < s + 2 := b.isLt; have : a.val < b.val := hab; omega
    let i : Fin (s + 1) := ⟨a.val, ha⟩
    have hle1 : a ≤ i.castSucc := le_refl a
    have hle2 : i.succ ≤ b := Fin.le_def.mpr (show a.val + 1 ≤ b.val from hab)
    have hadj : β.toOrderHom i.castSucc = β.toOrderHom i.succ :=
      le_antisymm (β.toOrderHom.monotone (Fin.castSucc_le_succ i))
        (by calc β.toOrderHom i.succ ≤ β.toOrderHom b := β.toOrderHom.monotone hle2
            _ = β.toOrderHom a := heq.symm
            _ ≤ β.toOrderHom i.castSucc := β.toOrderHom.monotone hle1)
    have hfac : SimplexCategory.σ i ≫ (SimplexCategory.δ i.castSucc ≫ β) = β := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
      show β.toOrderHom (i.castSucc.succAbove (i.predAbove t)) = β.toOrderHom t
      by_cases ht : t.val ≤ i.val
      · have h1 : t ≤ i.castSucc := Fin.le_def.mpr ht
        have hne_last : t ≠ Fin.last (s + 1) :=
          ne_of_lt (lt_of_le_of_lt h1 (Fin.castSucc_lt_last i))
        rw [Fin.predAbove_of_le_castSucc i t h1]
        by_cases hteq : t.val = i.val
        · have ht' : t = i.castSucc := Fin.ext hteq
          have hp' : t.castPred hne_last = i := Fin.ext hteq
          rw [hp', ht', Fin.succAbove_castSucc_self]
          exact hadj.symm
        · have h2 : (t.castPred hne_last).castSucc < i.castSucc :=
            Fin.lt_def.mpr (show t.val < i.val by omega)
          rw [Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
      · have h1 : i.castSucc < t := Fin.lt_def.mpr (Nat.lt_of_not_le ht)
        rw [Fin.predAbove_of_castSucc_lt i t h1]
        have h2 : i.castSucc ≤ (t.pred (Fin.ne_zero_of_lt h1)).castSucc :=
          Fin.le_def.mpr (show i.val ≤ t.val - 1 by omega)
        rw [Fin.succAbove_of_le_castSucc _ _ h2, Fin.succ_pred]
    have hbad : X.map (SimplexCategory.σ i).op (X.map (SimplexCategory.δ i.castSucc ≫ β).op z) = y := by
      rw [← Functor.map_comp_apply, ← op_comp, hfac, hz]
    exact hy (Nat.lt_succ_self s) (SimplexCategory.σ i) _ hbad

lemma strictMono_fin_val_ge {a b : ℕ} {f : Fin (a + 1) → Fin (b + 1)} (hf : StrictMono f) :
    ∀ (k : ℕ) (hk : k < a + 1), k ≤ (f ⟨k, hk⟩).val
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have ih := strictMono_fin_val_ge hf k (Nat.lt_of_succ_lt hk)
    have hlt : (f ⟨k, Nat.lt_of_succ_lt hk⟩).val < (f ⟨k + 1, hk⟩).val :=
      hf (Fin.lt_def.mpr (Nat.lt_succ_self k))
    omega

lemma strictMono_fin_le {a b : ℕ} {f : Fin (a + 1) → Fin (b + 1)} (hf : StrictMono f) :
    a ≤ b := by
  have h := strictMono_fin_val_ge hf a (Nat.lt_succ_self a)
  have hlt : (f ⟨a, Nat.lt_succ_self a⟩).val < b + 1 := (f ⟨a, Nat.lt_succ_self a⟩).isLt
  omega

lemma strictMono_fin_self_id {a : ℕ} {f : Fin (a + 1) → Fin (a + 1)} (hf : StrictMono f)
    (t : Fin (a + 1)) : f t = t := by
  apply Fin.ext
  have hge : t.val ≤ (f t).val := strictMono_fin_val_ge hf t.val t.isLt
  have hupper : ∀ (d : ℕ) (hd : d ≤ a), (f ⟨a - d, by omega⟩).val ≤ a - d := by
    intro d
    induction d with
    | zero => intro _; have := (f ⟨a, Nat.lt_succ_self a⟩).isLt; omega
    | succ d ih =>
      intro hd
      have h1 := ih (Nat.le_of_succ_le hd)
      have hlt : (f ⟨a - (d + 1), by omega⟩).val < (f ⟨a - d, by omega⟩).val :=
        hf (Fin.lt_def.mpr (show a - (d + 1) < a - d by omega))
      omega
  have hle := hupper (a - t.val) (Nat.sub_le a t.val)
  have hsub : a - (a - t.val) = t.val := by have : t.val < a + 1 := t.isLt; omega
  have hft : (f ⟨a - (a - t.val), by omega⟩).val = (f t).val :=
    congrArg (fun s => (f s).val) (Fin.ext hsub)
  omega

lemma surj_section_through {m : SimplexCategory} {r : ℕ} (α : m ⟶ ⦋r⦌)
    (hsurj : Function.Surjective α.toOrderHom) (t : Fin (m.len + 1)) :
    ∃ ι : ⦋r⦌ ⟶ m, ι ≫ α = 𝟙 ⦋r⦌ ∧ ι.toOrderHom (α.toOrderHom t) = t := by
  let g : Fin (r + 1) → Fin (m.len + 1) := fun j =>
    if j = α.toOrderHom t then t else Classical.choose (hsurj j)
  have hg : ∀ j, α.toOrderHom (g j) = j := fun j => by
    dsimp only [g]; split_ifs with h
    · exact h.symm
    · exact Classical.choose_spec (hsurj j)
  refine ⟨SimplexCategory.Hom.mk
    { toFun := g
      monotone' := fun j₁ j₂ hj => by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact le_refl _
        · by_contra hnot
          have hgt : g j₂ < g j₁ := lt_of_not_ge hnot
          have := α.toOrderHom.monotone (le_of_lt hgt)
          rw [hg j₁, hg j₂] at this
          exact not_le_of_gt hlt this }, ?_, if_pos rfl⟩
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; exact hg j

lemma ez_unique_dim {X : SSet.{0}} {r₁ r₂ : ℕ} {y₁ : X _⦋r₁⦌} {y₂ : X _⦋r₂⦌}
    (h₁ : IsNonDeg y₁) (h₂ : IsNonDeg y₂) {m : SimplexCategory}
    {α₁ : m ⟶ ⦋r₁⦌} {α₂ : m ⟶ ⦋r₂⦌}
    (hs₁ : Function.Surjective α₁.toOrderHom) (hs₂ : Function.Surjective α₂.toOrderHom)
    (heq : X.map α₁.op y₁ = X.map α₂.op y₂) : r₁ = r₂ := by
  have hle1 : r₁ ≤ r₂ := by
    obtain ⟨ι, hι, _⟩ := surj_section_through α₁ hs₁ 0
    have : X.map (ι ≫ α₂).op y₂ = y₁ := by
      rw [op_comp, Functor.map_comp_apply, ← heq, ← Functor.map_comp_apply, ← op_comp,
        hι, op_id, X.map_id]; rfl
    exact strictMono_fin_le (isNonDeg_strictMono h₁ (ι ≫ α₂) y₂ this)
  have hle2 : r₂ ≤ r₁ := by
    obtain ⟨ι, hι, _⟩ := surj_section_through α₂ hs₂ 0
    have : X.map (ι ≫ α₁).op y₁ = y₂ := by
      rw [op_comp, Functor.map_comp_apply, heq, ← Functor.map_comp_apply, ← op_comp,
        hι, op_id, X.map_id]; rfl
    exact strictMono_fin_le (isNonDeg_strictMono h₂ (ι ≫ α₁) y₁ this)
  exact Nat.le_antisymm hle1 hle2

lemma ez_unique_map {X : SSet.{0}} {r : ℕ} {y₁ y₂ : X _⦋r⦌}
    (h₁ : IsNonDeg y₁) {m : SimplexCategory}
    {α₁ α₂ : m ⟶ ⦋r⦌}
    (hs₁ : Function.Surjective α₁.toOrderHom)
    (heq : X.map α₁.op y₁ = X.map α₂.op y₂) : α₁ = α₂ ∧ y₁ = y₂ := by
  have hsec : ∀ (ι : ⦋r⦌ ⟶ m), ι ≫ α₁ = 𝟙 ⦋r⦌ → ι ≫ α₂ = 𝟙 ⦋r⦌ := fun ι hι => by
    have : X.map (ι ≫ α₂).op y₂ = y₁ := by
      rw [op_comp, Functor.map_comp_apply, ← heq, ← Functor.map_comp_apply, ← op_comp,
        hι, op_id, X.map_id]; rfl
    have hsm := isNonDeg_strictMono h₁ (ι ≫ α₂) y₂ this
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
    exact strictMono_fin_self_id hsm j
  refine ⟨?_, ?_⟩
  · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
    obtain ⟨ι, hι, ht⟩ := surj_section_through α₁ hs₁ t
    have h2 := congrArg (fun f => f.toOrderHom (α₁.toOrderHom t)) (hsec ι hι)
    change α₂.toOrderHom (ι.toOrderHom (α₁.toOrderHom t)) = α₁.toOrderHom t at h2
    rw [ht] at h2; exact h2.symm
  · obtain ⟨ι, hι, _⟩ := surj_section_through α₁ hs₁ 0
    have : X.map (ι ≫ α₂).op y₂ = y₁ := by
      rw [op_comp, Functor.map_comp_apply, ← heq, ← Functor.map_comp_apply, ← op_comp,
        hι, op_id, X.map_id]; rfl
    rw [hsec ι hι, op_id, X.map_id] at this; exact this.symm

lemma mem_ofSimplex_iff {X : SSet.{0}} {r : ℕ} (τ : X _⦋r⦌) {m : SimplexCategoryᵒᵖ}
    (x : X.obj m) :
    x ∈ (Subcomplex.ofSimplex τ).obj m ↔ ∃ α : m.unop ⟶ ⦋r⦌, X.map α.op τ = x :=
  Subcomplex.mem_ofSimplex_obj_iff τ x

/-- Single horn-pair attachment: if `τ : X _⦋m + 1⦌` and `X.δ k τ : X _⦋m⦌` are non-degenerate,
`X.δ k τ ∉ A`, all other faces `X.δ j τ ∈ A` (`j ≠ k`), and `w : E _⦋m + 1⦌` matches `f₀` on
those faces, then `f₀ : A ⟶ E` extends to `A ⊔ ofSimplex τ ⟶ E` sending `τ ↦ w`. -/
noncomputable def subcomplex_horn_attach {X E : SSet.{0}} (A : X.Subcomplex)
    {m : ℕ} (k : Fin (m + 2)) (τ : X _⦋m + 1⦌)
    (hτ : IsNonDeg τ) (hσ : IsNonDeg (X.δ k τ))
    (hσ_not : X.δ k τ ∉ A.obj (Opposite.op ⦋m⦌))
    (hfaces : ∀ (j : Fin (m + 2)), j ≠ k → X.δ j τ ∈ A.obj (Opposite.op ⦋m⦌))
    (f₀ : (A : SSet.{0}) ⟶ E)
    (w : E _⦋m + 1⦌)
    (hw : ∀ (j : Fin (m + 2)) (hj : j ≠ k),
      E.δ j w = f₀.app (Opposite.op ⦋m⦌) ⟨X.δ j τ, hfaces j hj⟩) :
    { f₁ : ((A ⊔ Subcomplex.ofSimplex τ : X.Subcomplex) : SSet.{0}) ⟶ E //
      (∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ A.obj n),
        f₁.app n ⟨x, Or.inl hx⟩ = f₀.app n ⟨x, hx⟩) ∧
      f₁.app (Opposite.op ⦋m + 1⦌) ⟨τ, Or.inr (Subcomplex.mem_ofSimplex_obj τ)⟩ = w } := by
  have hclassify : ∀ {n : SimplexCategory} (α : n ⟶ ⦋m + 1⦌),
      (∃ j : Fin (m + 2), j ≠ k ∧ ∀ t, α.toOrderHom t ≠ j) ∨
      Function.Surjective α.toOrderHom ∨
      (∃ α₀ : n ⟶ ⦋m⦌, Function.Surjective α₀.toOrderHom ∧ α = α₀ ≫ SimplexCategory.δ k) := by
    intro n α
    by_cases hmiss : ∃ j : Fin (m + 2), j ≠ k ∧ ∀ t, α.toOrderHom t ≠ j
    · exact Or.inl hmiss
    · right
      have hhit : ∀ j : Fin (m + 2), j ≠ k → ∃ t, α.toOrderHom t = j := fun j hj => by
        by_contra h; exact hmiss ⟨j, hj, fun t ht => h ⟨t, ht⟩⟩
      by_cases hk : ∃ t, α.toOrderHom t = k
      · left; intro j
        by_cases hjk : j = k
        · exact hjk ▸ hk
        · exact hhit j hjk
      · right
        have hkne : ∀ t, α.toOrderHom t ≠ k := fun t ht => hk ⟨t, ht⟩
        refine ⟨factorThroughδ α k hkne, fun i => ?_, (factorThroughδ_comp α k hkne).symm⟩
        obtain ⟨t, ht⟩ := hhit (k.succAbove i) (Fin.succAbove_ne k i)
        refine ⟨t, Fin.succAbove_right_injective (p := k) ?_⟩
        exact (succAbove_predAboveFin k (α.toOrderHom t) (hkne t)).trans ht
  have hagree_A : ∀ {n : SimplexCategoryᵒᵖ} (α : n.unop ⟶ ⦋m + 1⦌)
      (hA : X.map α.op τ ∈ A.obj n),
      f₀.app n ⟨X.map α.op τ, hA⟩ = E.map α.op w := by
    intro n α hA
    rcases hclassify α with ⟨j, hj, hne⟩ | hsurj | ⟨α₀, hsurj₀, hfac⟩
    · let α' := factorThroughδ α j hne
      have hfac : α' ≫ SimplexCategory.δ j = α := factorThroughδ_comp α j hne
      have hx : (⟨X.map α.op τ, hA⟩ : (A : SSet.{0}).obj n) =
          (A : SSet.{0}).map α'.op ⟨X.δ j τ, hfaces j hj⟩ := by
        apply Subtype.ext
        change X.map α.op τ = X.map α'.op (X.map (SimplexCategory.δ j).op τ)
        rw [← Functor.map_comp_apply, ← op_comp, hfac]
      rw [hx]
      refine (NatTrans.naturality_apply f₀ α'.op ⟨X.δ j τ, hfaces j hj⟩).trans ?_
      rw [← hw j hj]
      change E.map α'.op (E.map (SimplexCategory.δ j).op w) = E.map α.op w
      rw [← Functor.map_comp_apply, ← op_comp, hfac]
    · obtain ⟨ι, hι, _⟩ := surj_section_through α hsurj 0
      have hτA : τ ∈ A.obj (Opposite.op ⦋m + 1⦌) := by
        have h1 : X.map ι.op (X.map α.op τ) ∈ A.obj (Opposite.op ⦋m + 1⦌) := A.map ι.op hA
        rw [← Functor.map_comp_apply, ← op_comp, hι, op_id, X.map_id] at h1
        exact h1
      exact absurd (A.map (SimplexCategory.δ k).op hτA) hσ_not
    · obtain ⟨ι₀, hι₀, _⟩ := surj_section_through α₀ hsurj₀ 0
      have hσA : X.δ k τ ∈ A.obj (Opposite.op ⦋m⦌) := by
        have h1 : X.map ι₀.op (X.map α.op τ) ∈ A.obj (Opposite.op ⦋m⦌) := A.map ι₀.op hA
        rw [hfac, op_comp, Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
          hι₀, op_id, X.map_id] at h1
        exact h1
      exact absurd hσA hσ_not
  have hagree_off : ∀ {n : SimplexCategoryᵒᵖ} (α₁ α₂ : n.unop ⟶ ⦋m + 1⦌),
      X.map α₁.op τ = X.map α₂.op τ → X.map α₁.op τ ∉ A.obj n → α₁ = α₂ := by
    intro n α₁ α₂ heq hnotA
    have hnotmiss : ∀ (α : n.unop ⟶ ⦋m + 1⦌), X.map α.op τ ∉ A.obj n →
        ¬ ∃ j : Fin (m + 2), j ≠ k ∧ ∀ t, α.toOrderHom t ≠ j := by
      rintro α hna ⟨j, hj, hne⟩
      apply hna
      rw [← factorThroughδ_comp α j hne, op_comp, Functor.map_comp_apply]
      exact A.map _ (hfaces j hj)
    rcases hclassify α₁ with hm₁ | hs₁ | ⟨α₀₁, hs₀₁, hf₁⟩
    · exact absurd hm₁ (hnotmiss α₁ hnotA)
    · rcases hclassify α₂ with hm₂ | hs₂ | ⟨α₀₂, hs₀₂, hf₂⟩
      · exact absurd hm₂ (hnotmiss α₂ (heq ▸ hnotA))
      · exact (ez_unique_map hτ hs₁ heq).1
      · exfalso
        have heq' : X.map α₁.op τ = X.map α₀₂.op (X.δ k τ) := by
          rw [heq, hf₂, op_comp, Functor.map_comp_apply]; rfl
        have := ez_unique_dim hτ hσ hs₁ hs₀₂ heq'; omega
    · rcases hclassify α₂ with hm₂ | hs₂ | ⟨α₀₂, hs₀₂, hf₂⟩
      · exact absurd hm₂ (hnotmiss α₂ (heq ▸ hnotA))
      · exfalso
        have heq' : X.map α₀₁.op (X.δ k τ) = X.map α₂.op τ := by
          rw [← heq, hf₁, op_comp, Functor.map_comp_apply]; rfl
        have := ez_unique_dim hσ hτ hs₀₁ hs₂ heq'; omega
      · have heq' : X.map α₀₁.op (X.δ k τ) = X.map α₀₂.op (X.δ k τ) := by
          change X.map α₀₁.op (X.map (SimplexCategory.δ k).op τ) =
            X.map α₀₂.op (X.map (SimplexCategory.δ k).op τ)
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
            ← hf₁, ← hf₂, heq]
        rw [hf₁, hf₂, (ez_unique_map hσ hs₀₁ heq').1]
  let B : X.Subcomplex := A ⊔ Subcomplex.ofSimplex τ
  have hex : ∀ {n : SimplexCategoryᵒᵖ} (s : (B : SSet.{0}).obj n),
      s.1 ∉ A.obj n → ∃ α : n.unop ⟶ ⦋m + 1⦌, X.map α.op τ = s.1 := by
    intro n s hna
    rcases s.2 with ha | hb
    · exact absurd ha hna
    · exact (mem_ofSimplex_iff τ s.1).mp hb
  let appFn : ∀ (n : SimplexCategoryᵒᵖ), (B : SSet.{0}).obj n → E.obj n := fun n s =>
    if hA : s.1 ∈ A.obj n then f₀.app n ⟨s.1, hA⟩
    else E.map (Classical.choose (hex s hA)).op w
  have happ_τ : ∀ {n : SimplexCategoryᵒᵖ} (α : n.unop ⟶ ⦋m + 1⦌) (hB),
      appFn n ⟨X.map α.op τ, hB⟩ = E.map α.op w := by
    intro n α hB
    dsimp only [appFn]
    split_ifs with hA
    · exact hagree_A α hA
    · have hspec : X.map (Classical.choose (hex ⟨X.map α.op τ, hB⟩ hA)).op τ = X.map α.op τ :=
        Classical.choose_spec (hex ⟨X.map α.op τ, hB⟩ hA)
      have hna' : X.map (Classical.choose (hex ⟨X.map α.op τ, hB⟩ hA)).op τ ∉ A.obj n := by
        rw [hspec]; exact hA
      rw [hagree_off _ α hspec hna']
  refine ⟨{ app := fun n => TypeCat.ofHom (appFn n), naturality := ?_ }, ?_, ?_⟩
  · intro n₁ n₂ β
    apply congrArg TypeCat.ofHom; funext s
    change appFn n₂ ⟨X.map β s.1, B.map β s.2⟩ = E.map β (appFn n₁ s)
    by_cases hA : s.1 ∈ A.obj n₁
    · have hA₂ : X.map β s.1 ∈ A.obj n₂ := A.map β hA
      dsimp only [appFn]
      rw [dif_pos hA₂, dif_pos hA]
      exact NatTrans.naturality_apply f₀ β ⟨s.1, hA⟩
    · obtain ⟨α, hα⟩ := hex s hA
      have hs : s = ⟨X.map α.op τ, Or.inr ((mem_ofSimplex_iff τ _).mpr ⟨α, rfl⟩)⟩ :=
        Subtype.ext hα.symm
      have hmap_eq : X.map β s.1 = X.map (β.unop ≫ α).op τ := by
        rw [← hα, op_comp, Functor.map_comp_apply]; rfl
      have hs₂ : (⟨X.map β s.1, B.map β s.2⟩ : (B : SSet.{0}).obj n₂) =
          ⟨X.map (β.unop ≫ α).op τ, Or.inr ((mem_ofSimplex_iff τ _).mpr ⟨β.unop ≫ α, rfl⟩)⟩ :=
        Subtype.ext hmap_eq
      exact ((congrArg (appFn n₂) hs₂).trans (happ_τ (β.unop ≫ α) _)).trans
        ((Functor.map_comp_apply E α.op β w).trans
          (congrArg (E.map β) ((congrArg (appFn n₁) hs).trans (happ_τ α _)).symm))
  · intro n x hx
    change appFn n ⟨x, Or.inl hx⟩ = f₀.app n ⟨x, hx⟩
    dsimp only [appFn]; rw [dif_pos hx]
  · have h1 : X.map (𝟙 ⦋m + 1⦌).op τ = τ := by rw [op_id, X.map_id]; rfl
    have heq : (⟨τ, Or.inr (Subcomplex.mem_ofSimplex_obj τ)⟩ :
        (B : SSet.{0}).obj (Opposite.op ⦋m + 1⦌)) =
        ⟨X.map (𝟙 ⦋m + 1⦌).op τ, Or.inr ((mem_ofSimplex_iff τ _).mpr ⟨𝟙 ⦋m + 1⦌, rfl⟩)⟩ :=
      Subtype.ext h1.symm
    exact ((congrArg (appFn _) heq).trans (happ_τ (𝟙 ⦋m + 1⦌) _)).trans
      (by change E.map (𝟙 (Opposite.op ⦋m + 1⦌)) w = w; rw [E.map_id]; rfl)

/-- Single non-degenerate simplex extension across `∂Δ[d] ↪ Δ[d]`: if `σ : X _⦋d⦌` is
non-degenerate, `σ ∉ A`, all faces of `σ` lie in `A` (i.e. `(∂Δ[d]).ι ≫ yonedaEquiv.symm σ`
factors through `A`), and `w : E _⦋d⦌` matches `f₀` on `∂Δ[d]`, then `f₀ : A ⟶ E` extends
to `A ⊔ ofSimplex σ ⟶ E` sending `σ ↦ w`. -/
noncomputable def subcomplex_simplex_attach {X E : SSet.{0}} (A : X.Subcomplex)
    {d : ℕ} (σ : X _⦋d⦌) (hσ : IsNonDeg σ) (hnot : σ ∉ A.obj (Opposite.op ⦋d⦌))
    (hbdry : ∀ {n : SimplexCategory} (α : n ⟶ ⦋d⦌),
      ¬ Function.Surjective α.toOrderHom → X.map α.op σ ∈ A.obj (Opposite.op n))
    (f₀ : (A : SSet.{0}) ⟶ E)
    (w : (Δ[d] : SSet.{0}) ⟶ E)
    (hw : ∀ {n : SimplexCategory} (α : n ⟶ ⦋d⦌) (hns : ¬ Function.Surjective α.toOrderHom),
      f₀.app (Opposite.op n) ⟨X.map α.op σ, hbdry α hns⟩ =
        w.app (Opposite.op n) (stdSimplex.objEquiv.symm α)) :
    { f₁ : ((A ⊔ Subcomplex.ofSimplex σ : X.Subcomplex) : SSet.{0}) ⟶ E //
      (∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ A.obj n),
        f₁.app n ⟨x, Or.inl hx⟩ = f₀.app n ⟨x, hx⟩) ∧
      (∀ (n : SimplexCategory) (α : n ⟶ ⦋d⦌),
        f₁.app (Opposite.op n)
          ⟨X.map α.op σ, Or.inr ((mem_ofSimplex_iff σ _).mpr ⟨α, rfl⟩)⟩ =
          w.app (Opposite.op n) (stdSimplex.objEquiv.symm α)) } := by
  let B : X.Subcomplex := A ⊔ Subcomplex.ofSimplex σ
  have hns_of_A : ∀ {n : SimplexCategory} (α : n ⟶ ⦋d⦌),
      X.map α.op σ ∈ A.obj (Opposite.op n) → ¬ Function.Surjective α.toOrderHom := by
    intro n α hA hs
    obtain ⟨ι, hι, _⟩ := surj_section_through α hs 0
    have h1 : X.map ι.op (X.map α.op σ) ∈ A.obj (Opposite.op ⦋d⦌) := A.map ι.op hA
    rw [← Functor.map_comp_apply, ← op_comp, hι, op_id, X.map_id] at h1
    exact hnot h1
  have hex : ∀ {n : SimplexCategoryᵒᵖ} (s : (B : SSet.{0}).obj n),
      s.1 ∉ A.obj n → ∃ α : n.unop ⟶ ⦋d⦌, X.map α.op σ = s.1 := by
    intro n s hna
    rcases s.2 with ha | hb
    · exact absurd ha hna
    · exact (mem_ofSimplex_iff σ s.1).mp hb
  let appFn : ∀ (n : SimplexCategoryᵒᵖ), (B : SSet.{0}).obj n → E.obj n := fun n s =>
    if hA : s.1 ∈ A.obj n then f₀.app n ⟨s.1, hA⟩
    else w.app n (stdSimplex.objEquiv.symm (Classical.choose (hex s hA)))
  have happ_σ : ∀ {n : SimplexCategoryᵒᵖ} (α : n.unop ⟶ ⦋d⦌) (hB),
      appFn n ⟨X.map α.op σ, hB⟩ = w.app n (stdSimplex.objEquiv.symm α) := by
    intro n α hB
    dsimp only [appFn]; split_ifs with hA
    · exact hw α (hns_of_A α hA)
    · have hspec : X.map (Classical.choose (hex ⟨X.map α.op σ, hB⟩ hA)).op σ = X.map α.op σ :=
        Classical.choose_spec (hex ⟨X.map α.op σ, hB⟩ hA)
      have hs : Function.Surjective (Classical.choose (hex ⟨X.map α.op σ, hB⟩ hA)).toOrderHom := by
        by_contra hns
        have hmem := hbdry _ hns
        rw [hspec] at hmem; exact hA hmem
      rw [(ez_unique_map hσ hs hspec).1]
  refine ⟨{ app := fun n => TypeCat.ofHom (appFn n), naturality := ?_ }, ?_, ?_⟩
  · intro n₁ n₂ β
    apply congrArg TypeCat.ofHom; funext s
    change appFn n₂ ⟨X.map β s.1, B.map β s.2⟩ = E.map β (appFn n₁ s)
    by_cases hA : s.1 ∈ A.obj n₁
    · have hA₂ : X.map β s.1 ∈ A.obj n₂ := A.map β hA
      dsimp only [appFn]; rw [dif_pos hA₂, dif_pos hA]
      exact NatTrans.naturality_apply f₀ β ⟨s.1, hA⟩
    · obtain ⟨α, hα⟩ := hex s hA
      have hs : s = ⟨X.map α.op σ, Or.inr ((mem_ofSimplex_iff σ _).mpr ⟨α, rfl⟩)⟩ :=
        Subtype.ext hα.symm
      have hmap_eq : X.map β s.1 = X.map (β.unop ≫ α).op σ := by
        rw [← hα, op_comp, Functor.map_comp_apply]; rfl
      have hs₂ : (⟨X.map β s.1, B.map β s.2⟩ : (B : SSet.{0}).obj n₂) =
          ⟨X.map (β.unop ≫ α).op σ, Or.inr ((mem_ofSimplex_iff σ _).mpr ⟨β.unop ≫ α, rfl⟩)⟩ :=
        Subtype.ext hmap_eq
      refine ((congrArg (appFn n₂) hs₂).trans (happ_σ (β.unop ≫ α) _)).trans ?_
      refine Eq.trans ?_ (congrArg (E.map β) ((congrArg (appFn n₁) hs).trans (happ_σ α _)).symm)
      refine Eq.trans ?_ (NatTrans.naturality_apply w β (stdSimplex.objEquiv.symm α))
      exact congrArg (w.app n₂) (stdSimplex.objEquiv.injective rfl)
  · intro n x hx
    change appFn n ⟨x, Or.inl hx⟩ = f₀.app n ⟨x, hx⟩
    dsimp only [appFn]; rw [dif_pos hx]
  · intro n α; exact happ_σ α _

lemma isNonDeg_of_min_dim {X : SSet.{0}} (A : X.Subcomplex) {d : ℕ} (σ : X _⦋d⦌)
    (hnot : σ ∉ A.obj (Opposite.op ⦋d⦌))
    (hmin : ∀ ⦃q : ℕ⦄, q < d → ∀ (z : X _⦋q⦌), z ∈ A.obj (Opposite.op ⦋q⦌)) :
    IsNonDeg σ :=
  fun _ hq β z heq => hnot (heq ▸ A.map β.op (hmin hq z))

lemma mem_boundary_iff_not_surj {d : ℕ} {n : SimplexCategory} (α : n ⟶ ⦋d⦌) :
    stdSimplex.objEquiv.symm α ∈ (∂Δ[d]).obj (Opposite.op n) ↔
      ¬ Function.Surjective α.toOrderHom := by
  rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩ hs
    obtain ⟨t, ht⟩ := hs j
    rw [stdSimplex.mem_face_iff] at hj
    exact Finset.mem_singleton.not.mp (Finset.mem_compl.mp (hj t)) ht
  · intro hns
    have : ∃ j : Fin (d + 1), ∀ t, α.toOrderHom t ≠ j := by
      by_contra h; apply hns; intro j; by_contra hj
      exact h ⟨j, fun t ht => hj ⟨t, ht⟩⟩
    obtain ⟨j, hj⟩ := this
    refine ⟨j, ?_⟩
    rw [stdSimplex.mem_face_iff]
    exact fun t => Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr (hj t))

/-! ### 2. Trivial Kan fibrations lift against all subcomplex inclusions & are categorical equivs -/

def IsTrivialFib {A B : SSet.{0}} (φ : A ⟶ B) : Prop :=
  ∀ (d : ℕ) (u : (∂Δ[d] : SSet.{0}) ⟶ A) (v : (Δ[d] : SSet.{0}) ⟶ B),
    u ≫ φ = (∂Δ[d]).ι ≫ v →
    ∃ w : (Δ[d] : SSet.{0}) ⟶ A, (∂Δ[d]).ι ≫ w = u ∧ w ≫ φ = v

structure PartialLift {X A B : SSet.{0}} (φ : A ⟶ B) (U₀ : X.Subcomplex)
    (u₀ : (U₀ : SSet.{0}) ⟶ A) (v : X ⟶ B) where
  sub : X.Subcomplex
  le₀ : U₀ ≤ sub
  hom : (sub : SSet.{0}) ⟶ A
  ext₀ : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ U₀.obj n),
    hom.app n ⟨x, le₀ n hx⟩ = u₀.app n ⟨x, hx⟩
  over : hom ≫ φ = sub.ι ≫ v

instance partialLiftLE {X A B : SSet.{0}} (φ : A ⟶ B) (U₀ : X.Subcomplex)
    (u₀ : (U₀ : SSet.{0}) ⟶ A) (v : X ⟶ B) :
    PartialOrder (PartialLift φ U₀ u₀ v) where
  le P Q := ∃ h : P.sub ≤ Q.sub, ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ P.sub.obj n),
    Q.hom.app n ⟨x, h n hx⟩ = P.hom.app n ⟨x, hx⟩
  le_refl P := ⟨le_refl _, fun _ _ _ => rfl⟩
  le_trans P Q R := fun ⟨h1, e1⟩ ⟨h2, e2⟩ =>
    ⟨le_trans h1 h2, fun n x hx => (e2 n x (h1 n hx)).trans (e1 n x hx)⟩
  le_antisymm P Q := fun ⟨h1, e1⟩ ⟨h2, _⟩ => by
    have hs : P.sub = Q.sub := le_antisymm h1 h2
    cases P; cases Q; dsimp at hs e1; subst hs
    congr 1; apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
    exact (e1 n s.1 s.2).symm

lemma trivialFib_rlp_subcomplex {A B : SSet.{0}} {φ : A ⟶ B} (hφ : IsTrivialFib φ)
    (X : SSet.{0}) (U₀ : X.Subcomplex) (u₀ : (U₀ : SSet.{0}) ⟶ A) (v : X ⟶ B)
    (hcomm : u₀ ≫ φ = U₀.ι ≫ v) :
    ∃ w : X ⟶ A, U₀.ι ≫ w = u₀ ∧ w ≫ φ = v := by
  let P₀ : PartialLift φ U₀ u₀ v := ⟨U₀, le_refl _, u₀, fun _ _ _ => rfl, hcomm⟩
  have hchain : ∀ c : Set (PartialLift φ U₀ u₀ v), IsChain (· ≤ ·) c →
      BddAbove c := by
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨Pbase, hPbase⟩ := hne
      let U : X.Subcomplex := ⨆ P : c, P.1.sub
      have hmemU : ∀ {n} {x : X.obj n}, x ∈ U.obj n → ∃ P : c, x ∈ P.1.sub.obj n := by
        intro n x hx; rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx; exact hx
      have hcoh : ∀ {n} (x : X.obj n) (P₁ P₂ : c)
          (h₁ : x ∈ P₁.1.sub.obj n) (h₂ : x ∈ P₂.1.sub.obj n),
          P₁.1.hom.app n ⟨x, h₁⟩ = P₂.1.hom.app n ⟨x, h₂⟩ := by
        intro n x P₁ P₂ h₁ h₂
        rcases hc.total P₁.2 P₂.2 with ⟨hle, he⟩ | ⟨hle, he⟩
        · exact (he n x h₁).symm
        · exact he n x h₂
      let homU : (U : SSet.{0}) ⟶ A :=
        { app := fun n => TypeCat.ofHom fun s =>
            let P := Classical.choose (hmemU s.2)
            P.1.hom.app n ⟨s.1, Classical.choose_spec (hmemU s.2)⟩
          naturality := fun {n₁ n₂} β => by
            apply congrArg TypeCat.ofHom; funext s
            let P₁ := Classical.choose (hmemU s.2)
            have h₁ : s.1 ∈ P₁.1.sub.obj n₁ := Classical.choose_spec (hmemU s.2)
            let P₂ := Classical.choose (hmemU ((U : SSet.{0}).map β s).2)
            have h₂ : X.map β s.1 ∈ P₂.1.sub.obj n₂ :=
              Classical.choose_spec (hmemU ((U : SSet.{0}).map β s).2)
            exact (hcoh (X.map β s.1) P₂ P₁ h₂ (P₁.1.sub.map β h₁)).trans
              (NatTrans.naturality_apply P₁.1.hom β ⟨s.1, h₁⟩) }
      let Pub : PartialLift φ U₀ u₀ v :=
        { sub := U
          le₀ := le_trans Pbase.le₀ (le_iSup (fun P : c => P.1.sub) ⟨Pbase, hPbase⟩)
          hom := homU
          ext₀ := fun n x hx => by
            have hmem : x ∈ U.obj n :=
              (le_iSup (fun P : c => P.1.sub) ⟨Pbase, hPbase⟩) n (Pbase.le₀ n hx)
            exact (hcoh x _ ⟨Pbase, hPbase⟩ (Classical.choose_spec (hmemU hmem))
              (Pbase.le₀ n hx)).trans (Pbase.ext₀ n x hx)
          over := by
            apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
            let P := Classical.choose (hmemU s.2)
            have hP := Classical.choose_spec (hmemU s.2)
            exact congrArg (fun k => k.app n ⟨s.1, hP⟩) P.1.over }
      refine ⟨Pub, fun P hP => ⟨le_iSup (fun Q : c => Q.1.sub) ⟨P, hP⟩, fun n x hx => ?_⟩⟩
      have hmem : x ∈ U.obj n := (le_iSup (fun Q : c => Q.1.sub) ⟨P, hP⟩) n hx
      exact hcoh x _ ⟨P, hP⟩ (Classical.choose_spec (hmemU hmem)) hx
    · exact ⟨P₀, fun P hP => absurd ⟨P, hP⟩ hne⟩
  obtain ⟨M, _, hmax⟩ := zorn_le_nonempty₀ (Set.univ : Set (PartialLift φ U₀ u₀ v))
    (fun c _ hc _ _ => let ⟨ub, hub⟩ := hchain c hc; ⟨ub, Set.mem_univ _, hub⟩) P₀ (Set.mem_univ _)
  have htop : M.sub = ⊤ := by
    by_contra hne
    have hex : ∃ d : ℕ, ∃ σ : X _⦋d⦌, σ ∉ M.sub.obj (Opposite.op ⦋d⦌) := by
      by_contra hall; apply hne; ext n x
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      induction n using Opposite.rec with | op m =>
      have : ∀ z : X _⦋m.len⦌, z ∈ M.sub.obj (Opposite.op ⦋m.len⦌) := fun z => by
        by_contra hz; exact hall ⟨m.len, z, hz⟩
      exact this x
    let d := Nat.find hex
    obtain ⟨σ, hσ_not⟩ := Nat.find_spec hex
    have hmin : ∀ ⦃q : ℕ⦄, q < d → ∀ z : X _⦋q⦌, z ∈ M.sub.obj (Opposite.op ⦋q⦌) := by
      intro q hq z; by_contra hz; exact Nat.find_min hex hq ⟨z, hz⟩
    have hσ_nd : IsNonDeg σ := isNonDeg_of_min_dim M.sub σ hσ_not hmin
    have hbdry : ∀ {n : SimplexCategory} (α : n ⟶ ⦋d⦌),
        ¬ Function.Surjective α.toOrderHom → X.map α.op σ ∈ M.sub.obj (Opposite.op n) := by
      have hgen : ∀ (d' : ℕ) (σ' : X _⦋d'⦌),
          (∀ ⦃q : ℕ⦄, q < d' → ∀ z : X _⦋q⦌, z ∈ M.sub.obj (Opposite.op ⦋q⦌)) →
          ∀ {n : SimplexCategory} (α : n ⟶ ⦋d'⦌),
            ¬ Function.Surjective α.toOrderHom → X.map α.op σ' ∈ M.sub.obj (Opposite.op n) := by
        intro d' σ' hm' n α hns
        cases d' with
        | zero =>
          exfalso; apply hns; intro j
          exact ⟨0, Fin.ext (by
            have : j.val < 1 := j.isLt
            have : (α.toOrderHom 0).val < 1 := (α.toOrderHom 0).isLt; omega)⟩
        | succ r =>
          have hmiss : ∃ j : Fin (r + 2), ∀ t, α.toOrderHom t ≠ j := by
            by_contra h; apply hns; intro j; by_contra hj
            exact h ⟨j, fun t ht => hj ⟨t, ht⟩⟩
          obtain ⟨j, hj⟩ := hmiss
          rw [← factorThroughδ_comp α j hj, op_comp, Functor.map_comp_apply]
          exact M.sub.map _ (hm' (Nat.lt_succ_self r) (X.δ j σ'))
      exact fun {n} α hns => hgen d σ hmin α hns
    have hns_s : ∀ {n : SimplexCategoryᵒᵖ} (s : (∂Δ[d] : SSet.{0}).obj n),
        ¬ Function.Surjective (stdSimplex.objEquiv s.1).toOrderHom := fun {n} s =>
      (mem_boundary_iff_not_surj (stdSimplex.objEquiv s.1)).mp
        (by rw [Equiv.symm_apply_apply]; exact s.2)
    let u : (∂Δ[d] : SSet.{0}) ⟶ A :=
      { app := fun n => TypeCat.ofHom fun s =>
          M.hom.app (Opposite.op n.unop) ⟨X.map (stdSimplex.objEquiv s.1).op σ, hbdry _ (hns_s s)⟩
        naturality := fun {n₁ n₂} β => by
          apply congrArg TypeCat.ofHom; funext s
          have hnat := NatTrans.naturality_apply M.hom β
            ⟨X.map (stdSimplex.objEquiv s.1).op σ, hbdry _ (hns_s s)⟩
          have harg : (⟨X.map (stdSimplex.objEquiv ((∂Δ[d] : SSet.{0}).map β s).1).op σ,
              hbdry _ (hns_s ((∂Δ[d] : SSet.{0}).map β s))⟩ : (M.sub : SSet.{0}).obj n₂) =
              (M.sub : SSet.{0}).map β
                ⟨X.map (stdSimplex.objEquiv s.1).op σ, hbdry _ (hns_s s)⟩ := by
            apply Subtype.ext
            change X.map (β.unop ≫ stdSimplex.objEquiv s.1).op σ =
              X.map β (X.map (stdSimplex.objEquiv s.1).op σ)
            rw [op_comp, Functor.map_comp_apply]; rfl
          exact (congrArg (M.hom.app n₂) harg).trans hnat }
    let vσ : (Δ[d] : SSet.{0}) ⟶ B := SSet.yonedaEquiv.symm σ ≫ v
    have hyon : ∀ {n : SimplexCategory} (α : n ⟶ ⦋d⦌),
        (SSet.yonedaEquiv.symm σ).app (Opposite.op n) (stdSimplex.objEquiv.symm α) =
          X.map α.op σ := fun α => by
      have h := NatTrans.naturality_apply (SSet.yonedaEquiv.symm σ) α.op
        (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))
      have htop : (SSet.yonedaEquiv.symm σ).app (Opposite.op ⦋d⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)) = σ :=
        SSet.yonedaEquiv.apply_symm_apply σ
      have hmap : (Δ[d] : SSet.{0}).map α.op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)) =
          stdSimplex.objEquiv.symm α :=
        stdSimplex.objEquiv.injective (Category.comp_id α)
      exact (congrArg _ hmap.symm).trans (h.trans (congrArg (X.map α.op) htop))
    have huv : u ≫ φ = (∂Δ[d]).ι ≫ vσ := by
      apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
      have h1 := congrArg (fun k => k.app (Opposite.op n.unop)
        ⟨X.map (stdSimplex.objEquiv s.1).op σ, hbdry _ (hns_s s)⟩) M.over
      refine h1.trans ?_
      change v.app n (X.map (stdSimplex.objEquiv s.1).op σ) =
        v.app n ((SSet.yonedaEquiv.symm σ).app n s.1)
      exact congrArg (v.app n) (by
        have h2 := (hyon (stdSimplex.objEquiv s.1)).symm
        refine h2.trans (congrArg ((SSet.yonedaEquiv.symm σ).app n) (Equiv.symm_apply_apply _ _)))
    obtain ⟨w, hwu, hwv⟩ := hφ d u vσ huv
    obtain ⟨f₁, hf₁_ext, hf₁_σ⟩ := subcomplex_simplex_attach M.sub σ hσ_nd hσ_not hbdry M.hom w
      (fun {n} α hns => by
        have hmem : stdSimplex.objEquiv.{0}.symm α ∈ (boundary.{0} d).obj (Opposite.op n) :=
          (mem_boundary_iff_not_surj α).mpr hns
        have h1 := (congrArg (fun k => k.app (Opposite.op n)
          ⟨stdSimplex.objEquiv.{0}.symm α, hmem⟩) hwu).symm
        refine Eq.trans ?_ h1
        change M.hom.app _ ⟨X.map α.op σ, _⟩ =
          M.hom.app _ ⟨X.map (stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm α)).op σ, _⟩
        exact congrArg (M.hom.app _) (Subtype.ext
          (congrArg (fun f : n ⟶ ⦋d⦌ => X.map f.op σ)
            (Equiv.apply_symm_apply stdSimplex.objEquiv.{0} α).symm)))
    let M' : PartialLift φ U₀ u₀ v :=
      { sub := M.sub ⊔ Subcomplex.ofSimplex σ
        le₀ := le_trans M.le₀ le_sup_left
        hom := f₁
        ext₀ := fun n x hx => (hf₁_ext n x (M.le₀ n hx)).trans (M.ext₀ n x hx)
        over := by
          apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
          rcases s.2 with hM | hS
          · change φ.app n (f₁.app n ⟨s.1, Or.inl hM⟩) = v.app n s.1
            rw [hf₁_ext n s.1 hM]
            exact congrArg (fun k => k.app n ⟨s.1, hM⟩) M.over
          · obtain ⟨α, hα⟩ := (mem_ofSimplex_iff σ s.1).mp hS
            have hs : s = ⟨X.map α.op σ, Or.inr ((mem_ofSimplex_iff σ _).mpr ⟨α, rfl⟩)⟩ :=
              Subtype.ext hα.symm
            rw [hs]
            change φ.app (Opposite.op n.unop) (f₁.app (Opposite.op n.unop) _) =
              v.app (Opposite.op n.unop) (X.map α.op σ)
            rw [hf₁_σ n.unop α]
            have h2 := congrArg (fun k => k.app (Opposite.op n.unop)
              (stdSimplex.objEquiv.symm α)) hwv
            exact h2.trans (congrArg (v.app _) (hyon α)) }
    have hle : M ≤ M' := ⟨le_sup_left, hf₁_ext⟩
    have hge : M' ≤ M := hmax.le_of_ge (Set.mem_univ M') hle
    exact hσ_not (hge.1 (Opposite.op ⦋d⦌) (Or.inr (Subcomplex.mem_ofSimplex_obj σ)))
  let topIso : X ⟶ (M.sub : SSet.{0}) :=
    { app := fun n => TypeCat.ofHom fun x => ⟨x, by rw [htop]; trivial⟩ }
  refine ⟨topIso ≫ M.hom, ?_, ?_⟩
  · apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
    exact M.ext₀ n s.1 s.2
  · rw [Category.assoc, M.over]; rfl

/-! ### 3. Walking isomorphism `J` & homotopy equivalence => `IsCategoricalEquiv` -/

abbrev WalkingIso := Bool

instance walkingIsoCategory : SmallCategory WalkingIso where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def walkingIsoPt (b : WalkingIso) : (Δ[0] : SSet.{0}) ⟶ nerve WalkingIso :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ b)

noncomputable def sliceAt (A : SSet.{0}) (b : WalkingIso) : A ⟶ A ⊗ nerve WalkingIso :=
  (ρ_ A).inv ≫ (A ◁ (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{0}) ≫ walkingIsoPt b))

lemma sliceAt_app {A : SSet.{0}} (b : WalkingIso) (n : SimplexCategoryᵒᵖ) (x : A.obj n) :
    (sliceAt A b).app n x =
      (x, (nerve WalkingIso).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (ComposableArrows.mk₀ b)) := by
  apply Prod.ext
  · rfl
  · change (walkingIsoPt b).app n _ = _
    have h := NatTrans.naturality_apply (walkingIsoPt b)
      (SimplexCategory.const n.unop ⦋0⦌ 0).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have htop : (walkingIsoPt b).app (Opposite.op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        ComposableArrows.mk₀ b :=
      Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve WalkingIso) (n := ⦋0⦌))
        (ComposableArrows.mk₀ b)
    rw [htop] at h
    refine Eq.trans ?_ h
    exact congrArg _ (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

lemma prod_δ {A B : SSet.{0}} {n : ℕ} (j : Fin (n + 2)) (a : A _⦋n + 1⦌) (b : B _⦋n + 1⦌) :
    (A ⊗ B).map (SimplexCategory.δ j).op (a, b) = (A.δ j a, B.δ j b) := rfl

lemma prod_σ {A B : SSet.{0}} {n : ℕ} (j : Fin (n + 1)) (a : A _⦋n⦌) (b : B _⦋n⦌) :
    (A ⊗ B).map (SimplexCategory.σ j).op (a, b) = (A.σ j a, B.σ j b) := rfl

lemma natIso_of_walkingIso_homotopy {X Y : SSet.{0}} (F G : X ⟶ Y)
    (K : X ⊗ nerve WalkingIso ⟶ Y)
    (hF : sliceAt X false ≫ K = F) (hG : sliceAt X true ≫ K = G) :
    Nonempty ((hoFunctor.map F).toFunctor ≅ (hoFunctor.map G).toFunctor) := by
  have wext0 : ∀ {c₁ c₂ : (nerve WalkingIso) _⦋0⦌}, c₁.obj 0 = c₂.obj 0 → c₁ = c₂ :=
    fun h => ComposableArrows.ext₀ h
  have wext1 : ∀ {c₁ c₂ : (nerve WalkingIso) _⦋1⦌},
      c₁.obj 0 = c₂.obj 0 → c₁.obj 1 = c₂.obj 1 → c₁ = c₂ :=
    fun h0 h1 => ComposableArrows.ext₁ h0 h1 rfl
  have hslice0 : ∀ (b : WalkingIso) (x : X _⦋0⦌),
      K.app (Opposite.op ⦋0⦌) (x, ComposableArrows.mk₀ b) =
        (sliceAt X b ≫ K).app (Opposite.op ⦋0⦌) x := fun b x => by
    change _ = K.app (Opposite.op ⦋0⦌) ((sliceAt X b).app (Opposite.op ⦋0⦌) x)
    rw [sliceAt_app]; exact congrArg (K.app _) (Prod.ext rfl (wext0 rfl))
  have hslice1 : ∀ (b : WalkingIso) (e : X _⦋1⦌),
      K.app (Opposite.op ⦋1⦌)
        (e, ComposableArrows.mk₁ (show b ⟶ b from PUnit.unit)) =
        (sliceAt X b ≫ K).app (Opposite.op ⦋1⦌) e := fun b e => by
    change _ = K.app (Opposite.op ⦋1⦌) ((sliceAt X b).app (Opposite.op ⦋1⦌) e)
    rw [sliceAt_app]; exact congrArg (K.app _) (Prod.ext rfl (ComposableArrows.ext₁ rfl rfl rfl))
  let u01 : (false : WalkingIso) ⟶ true := PUnit.unit
  let u10 : (true : WalkingIso) ⟶ false := PUnit.unit
  let u00 : (false : WalkingIso) ⟶ false := PUnit.unit
  let u11 : (true : WalkingIso) ⟶ true := PUnit.unit
  let e01 : (nerve WalkingIso) _⦋1⦌ := ComposableArrows.mk₁ u01
  let e10 : (nerve WalkingIso) _⦋1⦌ := ComposableArrows.mk₁ u10
  let qY := CategoryTheory.Quotient.functor (OneTruncation₂.HoRel₂ ((truncation 2).obj Y))
  let frY := Cat.FreeRefl.quotientFunctor (OneTruncation₂ ((truncation 2).obj Y))
  let mkHoObj : Y _⦋0⦌ → hoFunctor.obj Y := fun a => qY.obj (frY.obj a)
  let mkHoHom : ∀ {a b : Y _⦋0⦌} (e : Y _⦋1⦌), Y.δ 1 e = a → Y.δ 0 e = b →
      (mkHoObj a ⟶ mkHoObj b) := fun e ha hb =>
    qY.map (frY.map (Quiver.Hom.toPath (Truncated.Edge.mk (X := (truncation 2).obj Y) e ha hb)))
  have hcomp : ∀ {a b c : Y _⦋0⦌} {f g h : Y _⦋1⦌} (hfa : Y.δ 1 f = a) (hfb : Y.δ 0 f = b)
      (hgb : Y.δ 1 g = b) (hgc : Y.δ 0 g = c) (hha : Y.δ 1 h = a) (hhc : Y.δ 0 h = c)
      (σ : Y _⦋2⦌), Y.δ 2 σ = f → Y.δ 0 σ = g → Y.δ 1 σ = h →
      mkHoHom f hfa hfb ≫ mkHoHom g hgb hgc = mkHoHom h hha hhc :=
    fun hfa hfb hgb hgc hha hhc σ h2 h0 h1 =>
      (qY.map_comp _ _).symm.trans
        ((congrArg qY.map (frY.map_comp _ _).symm).trans
          (CategoryTheory.Quotient.sound (OneTruncation₂.HoRel₂ ((truncation 2).obj Y))
            ⟨(⟨σ, h2, h0, h1⟩ : (Truncated.Edge.mk (X := (truncation 2).obj Y) _ hfa hfb).CompStruct
              (Truncated.Edge.mk _ hgb hgc) (Truncated.Edge.mk _ hha hhc))⟩))
  have hid : ∀ (a : Y _⦋0⦌) (h1 : Y.δ 1 (Y.σ 0 a) = a) (h0 : Y.δ 0 (Y.σ 0 a) = a),
      mkHoHom (Y.σ 0 a) h1 h0 = 𝟙 (mkHoObj a) := fun a h1 h0 => by
    have he : Truncated.Edge.mk (X := (truncation 2).obj Y) (Y.σ 0 a) h1 h0 =
        Truncated.Edge.id (X := (truncation 2).obj Y) a := rfl
    have hfr : frY.map (Quiver.Hom.toPath (Truncated.Edge.id (X := (truncation 2).obj Y) a)) =
        𝟙 (frY.obj (show Paths (OneTruncation₂ ((truncation 2).obj Y)) from a)) :=
      CategoryTheory.Quotient.sound (Cat.FreeReflRel _) ⟨⟩
    exact (congrArg (fun e => qY.map (frY.map (Quiver.Hom.toPath e))) he).trans
      ((congrArg qY.map hfr).trans (qY.map_id _))
  have hd1_s0 : ∀ (x : X _⦋0⦌), X.δ 1 (X.σ 0 x) = x := fun x => by
    change (X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.δ (0 : Fin 1).succ).op) x = x
    rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, X.map_id]; rfl
  have hd0_s0 : ∀ (x : X _⦋0⦌), X.δ 0 (X.σ 0 x) = x := fun x => by
    change (X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.δ (0 : Fin 1).castSucc).op) x = x
    rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, X.map_id]; rfl
  have hKδ : ∀ {n : ℕ} (j : Fin (n + 2)) (a : X _⦋n + 1⦌) (b : (nerve WalkingIso) _⦋n + 1⦌)
      {a' : X _⦋n⦌} {b' : (nerve WalkingIso) _⦋n⦌},
      X.δ j a = a' → (nerve WalkingIso).δ j b = b' →
      Y.δ j (K.app (Opposite.op ⦋n + 1⦌) ((a, b) : (X ⊗ nerve WalkingIso) _⦋n + 1⦌)) =
        K.app (Opposite.op ⦋n⦌) ((a', b') : (X ⊗ nerve WalkingIso) _⦋n⦌) :=
    fun {n} j a b {a' b'} ha hb =>
      (NatTrans.naturality_apply K (SimplexCategory.δ j).op
        ((a, b) : (X ⊗ nerve WalkingIso) _⦋n + 1⦌)).symm.trans
        (congrArg (K.app (Opposite.op ⦋n⦌))
          (show ((X.δ j a, (nerve WalkingIso).δ j b) : (X ⊗ nerve WalkingIso) _⦋n⦌) = (a', b') from
            Prod.ext ha hb))
  have hslice0' : ∀ (b : WalkingIso) (x : X _⦋0⦌) (H : X ⟶ Y),
      sliceAt X b ≫ K = H →
      K.app (Opposite.op ⦋0⦌) ((x, ComposableArrows.mk₀ b) : (X ⊗ nerve WalkingIso) _⦋0⦌) =
        H.app (Opposite.op ⦋0⦌) x := fun b x H hH =>
    (hslice0 b x).trans (congrArg (fun k => k.app _ x) hH)
  have hslice1' : ∀ (b : WalkingIso) (e : X _⦋1⦌) (H : X ⟶ Y),
      sliceAt X b ≫ K = H →
      K.app (Opposite.op ⦋1⦌)
        ((e, ComposableArrows.mk₁ (show b ⟶ b from PUnit.unit)) : (X ⊗ nerve WalkingIso) _⦋1⦌) =
        H.app (Opposite.op ⦋1⦌) e := fun b e H hH =>
    (hslice1 b e).trans (congrArg (fun k => k.app _ e) hH)
  let η : ∀ (x : X _⦋0⦌), mkHoObj (F.app _ x) ⟶ mkHoObj (G.app _ x) := fun x =>
    mkHoHom (K.app (Opposite.op ⦋1⦌) (X.σ 0 x, e01))
      ((hKδ 1 (X.σ 0 x) e01 (b' := ComposableArrows.mk₀ false) (hd1_s0 x) (wext0 rfl)).trans
        (hslice0' false x F hF))
      ((hKδ 0 (X.σ 0 x) e01 (b' := ComposableArrows.mk₀ true) (hd0_s0 x) (wext0 rfl)).trans
        (hslice0' true x G hG))
  let ηinv : ∀ (x : X _⦋0⦌), mkHoObj (G.app _ x) ⟶ mkHoObj (F.app _ x) := fun x =>
    mkHoHom (K.app (Opposite.op ⦋1⦌) (X.σ 0 x, e10))
      ((hKδ 1 (X.σ 0 x) e10 (b' := ComposableArrows.mk₀ true) (hd1_s0 x) (wext0 rfl)).trans
        (hslice0' true x G hG))
      ((hKδ 0 (X.σ 0 x) e10 (b' := ComposableArrows.mk₀ false) (hd0_s0 x) (wext0 rfl)).trans
        (hslice0' false x F hF))
  have hdeg1 : ∀ (x : X _⦋0⦌) (j : Fin 3), X.δ j (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    intro x j; fin_cases j
    · change (X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.δ (0 : Fin 2).castSucc).op) _ = _
      rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, X.map_id]; rfl
    · change (X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.δ (0 : Fin 2).succ).op) _ = _
      rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, X.map_id]; rfl
    · change (X.map (SimplexCategory.σ (0 : Fin 1).castSucc).op ≫
        X.map (SimplexCategory.δ (1 : Fin 2).succ).op) _ = _
      rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_gt (Fin.lt_def.mpr (by simp)),
        op_comp, X.map_comp]
      change X.σ 0 ((X.map (SimplexCategory.σ 0).op ≫
        X.map (SimplexCategory.δ (0 : Fin 1).succ).op) x) = _
      rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, X.map_id]; rfl
  have hη_left : ∀ x, η x ≫ ηinv x = 𝟙 _ := fun x => by
    let σJ : (nerve WalkingIso) _⦋2⦌ := ComposableArrows.mk₂ u01 u10
    let σ : Y _⦋2⦌ := K.app (Opposite.op ⦋2⦌) (X.σ 0 (X.σ 0 x), σJ)
    have hidY : K.app (Opposite.op ⦋1⦌) (X.σ 0 x, (nerve WalkingIso).δ 1 σJ) =
        Y.σ 0 (F.app _ x) := by
      have hJ : (nerve WalkingIso).δ 1 σJ =
          (nerve WalkingIso).σ 0 (ComposableArrows.mk₀ false) :=
        wext1 rfl rfl
      exact (congrArg (fun z => K.app _ ((X.σ 0 x, z) : (X ⊗ nerve WalkingIso) _⦋1⦌)) hJ).trans
        ((NatTrans.naturality_apply K (SimplexCategory.σ 0).op
          ((x, ComposableArrows.mk₀ false) : (X ⊗ nerve WalkingIso) _⦋0⦌)).trans
          (congrArg (Y.σ 0) (hslice0' false x F hF)))
    have hd2 : Y.δ 2 σ = K.app _ (X.σ 0 x, e01) :=
      hKδ 2 _ _ (hdeg1 x 2) (wext1 rfl rfl)
    have hd0 : Y.δ 0 σ = K.app _ (X.σ 0 x, e10) :=
      hKδ 0 _ _ (hdeg1 x 0) (wext1 rfl rfl)
    have hd1 : Y.δ 1 σ = Y.σ 0 (F.app _ x) :=
      (hKδ 1 _ _ (hdeg1 x 1) rfl).trans hidY
    have h1a : Y.δ 1 (Y.σ 0 (F.app _ x)) = F.app _ x := by
      change (Y.map (SimplexCategory.σ 0).op ≫ Y.map (SimplexCategory.δ (0 : Fin 1).succ).op) _ = _
      rw [← Y.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, Y.map_id]; rfl
    have h0a : Y.δ 0 (Y.σ 0 (F.app _ x)) = F.app _ x := by
      change (Y.map (SimplexCategory.σ 0).op ≫ Y.map (SimplexCategory.δ (0 : Fin 1).castSucc).op) _ = _
      rw [← Y.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, Y.map_id]; rfl
    exact (hcomp _ _ _ _ h1a h0a σ hd2 hd0 hd1).trans (hid _ h1a h0a)
  have hη_right : ∀ x, ηinv x ≫ η x = 𝟙 _ := fun x => by
    let σJ : (nerve WalkingIso) _⦋2⦌ := ComposableArrows.mk₂ u10 u01
    let σ : Y _⦋2⦌ := K.app (Opposite.op ⦋2⦌) (X.σ 0 (X.σ 0 x), σJ)
    have hidY : K.app (Opposite.op ⦋1⦌) (X.σ 0 x, (nerve WalkingIso).δ 1 σJ) =
        Y.σ 0 (G.app _ x) := by
      have hJ : (nerve WalkingIso).δ 1 σJ =
          (nerve WalkingIso).σ 0 (ComposableArrows.mk₀ true) :=
        wext1 rfl rfl
      exact (congrArg (fun z => K.app _ ((X.σ 0 x, z) : (X ⊗ nerve WalkingIso) _⦋1⦌)) hJ).trans
        ((NatTrans.naturality_apply K (SimplexCategory.σ 0).op
          ((x, ComposableArrows.mk₀ true) : (X ⊗ nerve WalkingIso) _⦋0⦌)).trans
          (congrArg (Y.σ 0) (hslice0' true x G hG)))
    have hd2 : Y.δ 2 σ = K.app _ (X.σ 0 x, e10) :=
      hKδ 2 _ _ (hdeg1 x 2) (wext1 rfl rfl)
    have hd0 : Y.δ 0 σ = K.app _ (X.σ 0 x, e01) :=
      hKδ 0 _ _ (hdeg1 x 0) (wext1 rfl rfl)
    have hd1 : Y.δ 1 σ = Y.σ 0 (G.app _ x) :=
      (hKδ 1 _ _ (hdeg1 x 1) rfl).trans hidY
    have h1a : Y.δ 1 (Y.σ 0 (G.app _ x)) = G.app _ x := by
      change (Y.map (SimplexCategory.σ 0).op ≫ Y.map (SimplexCategory.δ (0 : Fin 1).succ).op) _ = _
      rw [← Y.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, Y.map_id]; rfl
    have h0a : Y.δ 0 (Y.σ 0 (G.app _ x)) = G.app _ x := by
      change (Y.map (SimplexCategory.σ 0).op ≫ Y.map (SimplexCategory.δ (0 : Fin 1).castSucc).op) _ = _
      rw [← Y.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, Y.map_id]; rfl
    exact (hcomp _ _ _ _ h1a h0a σ hd2 hd0 hd1).trans (hid _ h1a h0a)
  let qX := CategoryTheory.Quotient.functor (OneTruncation₂.HoRel₂ ((truncation 2).obj X))
  let frX := Cat.FreeRefl.quotientFunctor (OneTruncation₂ ((truncation 2).obj X))
  have hnat_edge : ∀ {x₁ x₂ : X _⦋0⦌} (e : Truncated.Edge (X := (truncation 2).obj X) x₁ x₂),
      (hoFunctor.map F).toFunctor.map (qX.map (frX.map (Quiver.Hom.toPath e))) ≫ η x₂ =
      η x₁ ≫ (hoFunctor.map G).toFunctor.map (qX.map (frX.map (Quiver.Hom.toPath e))) := by
    intro x₁ x₂ e
    have hx₁ : X.δ 1 e.edge = x₁ := e.src_eq
    have hx₂ : X.δ 0 e.edge = x₂ := e.tgt_eq
    let τL : Y _⦋2⦌ := K.app (Opposite.op ⦋2⦌) (X.σ 1 e.edge, ComposableArrows.mk₂ u00 u01)
    let τU : Y _⦋2⦌ := K.app (Opposite.op ⦋2⦌) (X.σ 0 e.edge, ComposableArrows.mk₂ u01 u11)
    let diag : Y _⦋1⦌ := K.app (Opposite.op ⦋1⦌) (e.edge, e01)
    have hd1 : Y.δ 1 diag = F.app _ x₁ :=
      (hKδ 1 _ _ (b' := ComposableArrows.mk₀ false) hx₁ (wext0 rfl)).trans (hslice0' false x₁ F hF)
    have hd0 : Y.δ 0 diag = G.app _ x₂ :=
      (hKδ 0 _ _ (b' := ComposableArrows.mk₀ true) hx₂ (wext0 rfl)).trans (hslice0' true x₂ G hG)
    have hL2 : Y.δ 2 τL = F.app (Opposite.op ⦋1⦌) e.edge :=
      (hKδ 2 _ _ (a' := e.edge) (b' := ComposableArrows.mk₁ u00) (by
        change (X.map (SimplexCategory.σ 1).op ≫ X.map (SimplexCategory.δ (1 : Fin 2).succ).op) _ = _
        rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, X.map_id]; rfl)
        (wext1 rfl rfl)).trans
        (hslice1' false e.edge F hF)
    have hL0 : Y.δ 0 τL = K.app _ (X.σ 0 x₂, e01) :=
      hKδ 0 _ _ (by
        change (X.map (SimplexCategory.σ (0 : Fin 1).succ).op ≫
          X.map (SimplexCategory.δ (0 : Fin 2).castSucc).op) _ = _
        rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_le (le_refl 0),
          op_comp, X.map_comp]; exact congrArg (X.σ 0) hx₂)
        (wext1 rfl rfl)
    have hL1 : Y.δ 1 τL = diag :=
      hKδ 1 _ _ (a' := e.edge) (b' := e01) (by
        change (X.map (SimplexCategory.σ 1).op ≫ X.map (SimplexCategory.δ (1 : Fin 2).castSucc).op) _ = _
        rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, X.map_id]; rfl)
        (wext1 rfl rfl)
    have hU2 : Y.δ 2 τU = K.app _ (X.σ 0 x₁, e01) :=
      hKδ 2 _ _ (by
        change (X.map (SimplexCategory.σ (0 : Fin 1).castSucc).op ≫
          X.map (SimplexCategory.δ (1 : Fin 2).succ).op) _ = _
        rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_gt (Fin.lt_def.mpr (by simp)),
          op_comp, X.map_comp]; exact congrArg (X.σ 0) hx₁)
        (wext1 rfl rfl)
    have hU0 : Y.δ 0 τU = G.app (Opposite.op ⦋1⦌) e.edge :=
      (hKδ 0 _ _ (a' := e.edge) (b' := ComposableArrows.mk₁ u11) (by
        change (X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.δ (0 : Fin 2).castSucc).op) _ = _
        rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, X.map_id]; rfl)
        (wext1 rfl rfl)).trans
        (hslice1' true e.edge G hG)
    have hU1 : Y.δ 1 τU = diag :=
      hKδ 1 _ _ (a' := e.edge) (b' := e01) (by
        change (X.map (SimplexCategory.σ 0).op ≫ X.map (SimplexCategory.δ (0 : Fin 2).succ).op) _ = _
        rw [← X.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, X.map_id]; rfl)
        (wext1 rfl rfl)
    have hFmap : (hoFunctor.map F).toFunctor.map (qX.map (frX.map (Quiver.Hom.toPath e))) =
        mkHoHom (F.app _ e.edge)
          ((NatTrans.naturality_apply F (SimplexCategory.δ 1).op e.edge).symm.trans (congrArg _ hx₁))
          ((NatTrans.naturality_apply F (SimplexCategory.δ 0).op e.edge).symm.trans (congrArg _ hx₂)) := by
      change 𝟙 _ ≫ mkHoHom (F.app _ e.edge) _ _ = mkHoHom (F.app _ e.edge) _ _
      exact Category.id_comp _
    have hGmap : (hoFunctor.map G).toFunctor.map (qX.map (frX.map (Quiver.Hom.toPath e))) =
        mkHoHom (G.app _ e.edge)
          ((NatTrans.naturality_apply G (SimplexCategory.δ 1).op e.edge).symm.trans (congrArg _ hx₁))
          ((NatTrans.naturality_apply G (SimplexCategory.δ 0).op e.edge).symm.trans (congrArg _ hx₂)) := by
      change 𝟙 _ ≫ mkHoHom (G.app _ e.edge) _ _ = mkHoHom (G.app _ e.edge) _ _
      exact Category.id_comp _
    exact ((congrArg (fun k => k ≫ η x₂) hFmap).trans
      (hcomp _ _ _ _ hd1 hd0 τL hL2 hL0 hL1)).trans
      ((hcomp _ _ _ _ hd1 hd0 τU hU2 hU0 hU1).symm.trans
        (congrArg (fun k => η x₁ ≫ k) hGmap.symm))
  have hnat_path : ∀ {x₁ x₂ : OneTruncation₂ ((truncation 2).obj X)} (p : Quiver.Path x₁ x₂),
      (hoFunctor.map F).toFunctor.map (qX.map (frX.map p)) ≫ η x₂ =
      η x₁ ≫ (hoFunctor.map G).toFunctor.map (qX.map (frX.map p)) := by
    intro x₁ x₂ p
    induction p with
    | nil =>
      have hFid : (hoFunctor.map F).toFunctor.map (qX.map (frX.map (Quiver.Path.nil (a := x₁)))) =
          𝟙 _ := ((congrArg (hoFunctor.map F).toFunctor.map
            ((congrArg qX.map (frX.map_id _)).trans (qX.map_id _))).trans
            ((hoFunctor.map F).toFunctor.map_id _))
      have hGid : (hoFunctor.map G).toFunctor.map (qX.map (frX.map (Quiver.Path.nil (a := x₁)))) =
          𝟙 _ := ((congrArg (hoFunctor.map G).toFunctor.map
            ((congrArg qX.map (frX.map_id _)).trans (qX.map_id _))).trans
            ((hoFunctor.map G).toFunctor.map_id _))
      exact ((congrArg (fun k => k ≫ η x₁) hFid).trans (Category.id_comp _)).trans
        ((Category.comp_id _).symm.trans (congrArg (fun k => η x₁ ≫ k) hGid.symm))
    | @cons y z p e ih =>
      let pHom : (Paths.of _).obj x₁ ⟶ (Paths.of _).obj y := p
      let eHom : (Paths.of _).obj y ⟶ (Paths.of _).obj z := Quiver.Hom.toPath e
      have hpc : frX.map (show (Paths.of _).obj x₁ ⟶ (Paths.of _).obj z from p.cons e) =
          frX.map pHom ≫ frX.map eHom :=
        frX.map_comp pHom eHom
      have hqF := ((congrArg (fun k => (hoFunctor.map F).toFunctor.map (qX.map k)) hpc).trans
        (congrArg (hoFunctor.map F).toFunctor.map (qX.map_comp _ _))).trans
        ((hoFunctor.map F).toFunctor.map_comp _ _)
      have hqG := ((congrArg (fun k => (hoFunctor.map G).toFunctor.map (qX.map k)) hpc).trans
        (congrArg (hoFunctor.map G).toFunctor.map (qX.map_comp _ _))).trans
        ((hoFunctor.map G).toFunctor.map_comp _ _)
      exact (congrArg (· ≫ η z) hqF).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hnat_edge e)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) ih).trans
                ((Category.assoc _ _ _).trans (congrArg (η x₁ ≫ ·) hqG.symm))))))
  let natPaths : (frX ⋙ qX) ⋙ (hoFunctor.map F).toFunctor ⟶
      (frX ⋙ qX) ⋙ (hoFunctor.map G).toFunctor :=
    { app := fun x => η x, naturality := fun {_ _} p => hnat_path p }
  let natPre : qX ⋙ (hoFunctor.map F).toFunctor ⟶ qX ⋙ (hoFunctor.map G).toFunctor :=
    CategoryTheory.Quotient.natTransLift (Cat.FreeReflRel _) natPaths
  let natHom : (hoFunctor.map F).toFunctor ⟶ (hoFunctor.map G).toFunctor :=
    CategoryTheory.Quotient.natTransLift (OneTruncation₂.HoRel₂ ((truncation 2).obj X)) natPre
  have hnat_inv_path : ∀ {a b : OneTruncation₂ ((truncation 2).obj X)} (p : Quiver.Path a b),
      (hoFunctor.map G).toFunctor.map (qX.map (frX.map p)) ≫ ηinv b =
      ηinv a ≫ (hoFunctor.map F).toFunctor.map (qX.map (frX.map p)) := fun {a b} p => by
    let gM := (hoFunctor.map G).toFunctor.map (qX.map (frX.map p))
    let fM := (hoFunctor.map F).toFunctor.map (qX.map (frX.map p))
    have h : fM ≫ η b = η a ≫ gM := hnat_path p
    have h1 : (ηinv a ≫ η a) ≫ (gM ≫ ηinv b) = ηinv a ≫ fM ≫ (η b ≫ ηinv b) :=
      (Category.assoc (ηinv a) (η a) (gM ≫ ηinv b)).trans
        ((congrArg (ηinv a ≫ ·)
          ((Category.assoc (η a) gM (ηinv b)).symm.trans
            ((congrArg (· ≫ ηinv b) h.symm).trans (Category.assoc fM (η b) (ηinv b))))))
    exact (Category.id_comp (gM ≫ ηinv b)).symm.trans
      (((congrArg (· ≫ (gM ≫ ηinv b)) (hη_right a).symm).trans h1).trans
        (congrArg (fun k => ηinv a ≫ fM ≫ k) (hη_left b) |>.trans
          (congrArg (ηinv a ≫ ·) (Category.comp_id fM))))
  let natInvPaths : (frX ⋙ qX) ⋙ (hoFunctor.map G).toFunctor ⟶
      (frX ⋙ qX) ⋙ (hoFunctor.map F).toFunctor :=
    { app := fun x => ηinv x, naturality := fun {_ _} p => hnat_inv_path p }
  let natInvPre : qX ⋙ (hoFunctor.map G).toFunctor ⟶ qX ⋙ (hoFunctor.map F).toFunctor :=
    CategoryTheory.Quotient.natTransLift (Cat.FreeReflRel _) natInvPaths
  let natInv : (hoFunctor.map G).toFunctor ⟶ (hoFunctor.map F).toFunctor :=
    CategoryTheory.Quotient.natTransLift (OneTruncation₂.HoRel₂ ((truncation 2).obj X)) natInvPre
  refine ⟨{ hom := natHom, inv := natInv, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply CategoryTheory.Quotient.natTrans_ext
    apply CategoryTheory.Quotient.natTrans_ext
    ext x; exact hη_left x
  · apply CategoryTheory.Quotient.natTrans_ext
    apply CategoryTheory.Quotient.natTrans_ext
    ext x; exact hη_right x

lemma isEquiv_of_natIsos {C₁ C₂ : Type} [Category C₁] [Category C₂]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₁) (u : 𝟭 C₁ ≅ F ⋙ G) (c : G ⋙ F ≅ 𝟭 C₂) :
    F.IsEquivalence := by
  have hfaith_F : F.Faithful :=
    ⟨fun {X Y} {f₁ f₂} hf => by
      have h1 := u.hom.naturality f₁
      have h2 := u.hom.naturality f₂
      dsimp at h1 h2
      have h3 : f₁ ≫ u.hom.app Y = f₂ ≫ u.hom.app Y :=
        h1.trans ((congrArg (u.hom.app X ≫ G.map ·) hf).trans h2.symm)
      exact (cancel_mono (u.hom.app Y)).mp h3⟩
  have hfaith_G : G.Faithful :=
    ⟨fun {X Y} {g₁ g₂} hg => by
      have h1 := c.hom.naturality g₁
      have h2 := c.hom.naturality g₂
      dsimp at h1 h2
      have h3 : c.hom.app X ≫ g₁ = c.hom.app X ≫ g₂ :=
        h1.symm.trans ((congrArg (F.map · ≫ c.hom.app Y) hg).trans h2)
      exact (cancel_epi (c.hom.app X)).mp h3⟩
  have hfull_F : F.Full :=
    { map_surjective := fun {X Y} w =>
        ⟨u.hom.app X ≫ G.map w ≫ u.inv.app Y, hfaith_G.map_injective (by
          have hn := u.hom.naturality (u.hom.app X ≫ G.map w ≫ u.inv.app Y)
          dsimp at hn
          have h1 : u.hom.app X ≫ G.map (F.map (u.hom.app X ≫ G.map w ≫ u.inv.app Y)) =
              u.hom.app X ≫ G.map w := by
            rw [← hn, Category.assoc, Category.assoc, u.inv_hom_id_app]
            exact congrArg (u.hom.app X ≫ ·) (Category.comp_id (G.map w))
          exact (cancel_epi (u.hom.app X)).mp h1)⟩ }
  exact { faithful := hfaith_F, full := hfull_F, essSurj := ⟨fun Y => ⟨G.obj Y, ⟨c.app Y⟩⟩⟩ }

lemma ssetPre_id' (Z Q : SSet.{0}) : ssetPre (𝟙 Z) Q = 𝟙 (ssetFun Z Q) :=
  NatTrans.ext (funext fun n => congrArg TypeCat.ofHom (funext fun g =>
    (congrArg (· ≫ g) (MonoidalCategory.id_whiskerRight (X := Z) (stdSimplex.obj n.unop))).trans
      (Category.id_comp g)))

lemma ssetPre_comp' {Z₁ Z₂ Z₃ : SSet.{0}} (a : Z₁ ⟶ Z₂) (b : Z₂ ⟶ Z₃) (Q : SSet.{0}) :
    ssetPre (a ≫ b) Q = ssetPre b Q ≫ ssetPre a Q :=
  NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun g =>
    (congrArg (· ≫ g) (MonoidalCategory.comp_whiskerRight a b _)).trans
      (Category.assoc _ _ g)))

def ssetPreHomotopy {A : SSet.{0}} (H : A ⊗ nerve WalkingIso ⟶ A) (Q : SSet.{0}) :
    ssetFun A Q ⊗ nerve WalkingIso ⟶ ssetFun A Q where
  app n := TypeCat.ofHom fun gj =>
    { app := fun m => TypeCat.ofHom fun as =>
        gj.1.app m ((H.app m
          ((as.1, (nerve WalkingIso).map (stdSimplex.objEquiv as.2).op gj.2) :
            (A ⊗ nerve WalkingIso).obj m),
          as.2) : (A ⊗ stdSimplex.obj n.unop).obj m)
      naturality := fun {m₁ m₂} γ => by
        apply congrArg TypeCat.ofHom; funext as
        have hJ := Functor.map_comp_apply (nerve WalkingIso) (stdSimplex.objEquiv as.2).op γ gj.2
        have hH := (congrArg (fun z => H.app m₂ ((A.map γ as.1, z) :
            (A ⊗ nerve WalkingIso).obj m₂)) hJ).trans
          (NatTrans.naturality_apply H γ ((as.1,
            (nerve WalkingIso).map (stdSimplex.objEquiv as.2).op gj.2) :
            (A ⊗ nerve WalkingIso).obj m₁))
        exact (congrArg (fun x => gj.1.app m₂ ((x, (stdSimplex.obj n.unop).map γ as.2) :
            (A ⊗ stdSimplex.obj n.unop).obj m₂)) hH).trans
          (NatTrans.naturality_apply gj.1 γ ((H.app m₁ ((as.1,
            (nerve WalkingIso).map (stdSimplex.objEquiv as.2).op gj.2) :
            (A ⊗ nerve WalkingIso).obj m₁), as.2) : (A ⊗ stdSimplex.obj n.unop).obj m₁)) }
  naturality {_ _} β := by
    apply congrArg TypeCat.ofHom; funext gj
    apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext as
    exact congrArg (fun z => gj.1.app m ((H.app m ((as.1, z) : (A ⊗ nerve WalkingIso).obj m),
        (stdSimplex.map β.unop).app m as.2) : (A ⊗ stdSimplex.obj _).obj m))
      (Functor.map_comp_apply (nerve WalkingIso) β (stdSimplex.objEquiv as.2).op gj.2).symm

lemma ssetPreHomotopy_slice {A : SSet.{0}} (H : A ⊗ nerve WalkingIso ⟶ A) (Q : SSet.{0})
    (b : WalkingIso) :
    sliceAt (ssetFun A Q) b ≫ ssetPreHomotopy H Q = ssetPre (sliceAt A b ≫ H) Q := by
  let J := nerve WalkingIso
  let b0 : J _⦋0⦌ := ComposableArrows.mk₀ b
  apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext g
  apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext as
  have hJeq : J.map (stdSimplex.objEquiv as.2).op
      (J.map (SimplexCategory.const n.unop ⦋0⦌ 0).op b0) =
      J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op b0 :=
    (Functor.map_comp_apply J (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (stdSimplex.objEquiv as.2).op b0).symm
  exact congrArg (fun z => g.app m ((H.app m ((as.1, z) : (A ⊗ J).obj m), as.2) :
    (A ⊗ stdSimplex.obj n.unop).obj m)) hJeq

def catHomEqIso {C₁ C₂ : Cat.{0, 0}} {f g : C₁ ⟶ C₂} (h : f = g) :
    f.toFunctor ≅ g.toFunctor := by
  cases h; exact Iso.refl _

lemma isEquiv_of_hoMap_homotopy {U V : SSet.{0}} (f : U ⟶ V) (g : V ⟶ U)
    (hfg : f ≫ g = 𝟙 U)
    (isoGF : (hoFunctor.map (g ≫ f)).toFunctor ≅ (hoFunctor.map (𝟙 V)).toFunctor) :
    (hoFunctor.map f).toFunctor.IsEquivalence :=
  isEquiv_of_natIsos (hoFunctor.map f).toFunctor (hoFunctor.map g).toFunctor
    ((catHomEqIso (hoFunctor.map_id U)).symm ≪≫
      catHomEqIso (congrArg hoFunctor.map hfg.symm) ≪≫
      catHomEqIso (hoFunctor.map_comp f g))
    ((catHomEqIso (hoFunctor.map_comp g f)).symm ≪≫
      isoGF ≪≫ catHomEqIso (hoFunctor.map_id V))

lemma ssetPre_homotopy_isEquivalence {A B : SSet.{0}} (φ : A ⟶ B) (ψ : B ⟶ A)
    (hret : ψ ≫ φ = 𝟙 B)
    (H : A ⊗ nerve WalkingIso ⟶ A)
    (hH0 : sliceAt A false ≫ H = φ ≫ ψ) (hH1 : sliceAt A true ≫ H = 𝟙 A)
    (Q : SSet.{0}) :
    (hoFunctor.map (ssetPre φ Q)).toFunctor.IsEquivalence := by
  have hK0 : sliceAt (ssetFun A Q) false ≫ ssetPreHomotopy H Q =
      ssetPre ψ Q ≫ ssetPre φ Q :=
    (ssetPreHomotopy_slice H Q false).trans
      ((congrArg (fun k => ssetPre k Q) hH0).trans (ssetPre_comp' φ ψ Q))
  have hK1 : sliceAt (ssetFun A Q) true ≫ ssetPreHomotopy H Q = 𝟙 (ssetFun A Q) :=
    (ssetPreHomotopy_slice H Q true).trans
      ((congrArg (fun k => ssetPre k Q) hH1).trans (ssetPre_id' A Q))
  obtain ⟨isoGF⟩ := natIso_of_walkingIso_homotopy _ _ (ssetPreHomotopy H Q) hK0 hK1
  exact isEquiv_of_hoMap_homotopy (ssetPre φ Q) (ssetPre ψ Q)
    ((ssetPre_comp' ψ φ Q).symm.trans
      ((congrArg (fun k => ssetPre k Q) hret).trans (ssetPre_id' B Q)))
    isoGF

lemma trivialFib_isCategoricalEquiv {A B : SSet.{0}} {φ : A ⟶ B} (hφ : IsTrivialFib φ)
    (Q : SSet.{0}) :
    (hoFunctor.map (ssetPre φ Q)).toFunctor.IsEquivalence := by
  -- Step 1: section `ψ : B ⟶ A` with `ψ ≫ φ = 𝟙 B` via RLP against `⊥ ≤ ⊤` in `B`
  let botHom : ((⊥ : B.Subcomplex) : SSet.{0}) ⟶ A :=
    { app := fun _ => TypeCat.ofHom fun s => False.elim s.2
      naturality := fun {_ _} _ => congrArg TypeCat.ofHom (funext fun s => False.elim s.2) }
  obtain ⟨ψ, _, hψφ⟩ := trivialFib_rlp_subcomplex hφ B ⊥ botHom (𝟙 B)
    (by apply NatTrans.ext; funext _; apply congrArg TypeCat.ofHom; funext s; exact False.elim s.2)
  let J := nerve WalkingIso
  have hJconst : ∀ {n₁ n₂ : SimplexCategoryᵒᵖ} (β : n₁ ⟶ n₂) (b : WalkingIso),
      J.map β (J.map (SimplexCategory.const n₁.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ b)) =
        J.map (SimplexCategory.const n₂.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ b) :=
    fun {n₁ _} β b =>
      (Functor.map_comp_apply J (SimplexCategory.const n₁.unop ⦋0⦌ 0).op β
        (show J _⦋0⦌ from ComposableArrows.mk₀ b)).symm
  let ends : (A ⊗ J).Subcomplex :=
    { obj := fun n => { s | s.2 = J.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
          (ComposableArrows.mk₀ false) ∨
        s.2 = J.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ true) }
      map := fun β _ hs => hs.imp
        (fun h0 => (congrArg (J.map β) h0).trans (hJconst β false))
        (fun h1 => (congrArg (J.map β) h1).trans (hJconst β true)) }
  have hdisj : ∀ {n : SimplexCategoryᵒᵖ},
      J.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ false) ≠
        J.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ true) := by
    intro n heq
    have := congrArg (fun c => c.obj 0) heq
    exact Bool.false_ne_true this
  let u₀ : (ends : SSet.{0}) ⟶ A :=
    { app := fun n => TypeCat.ofHom fun s =>
        if s.1.2 = J.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ false)
        then (φ ≫ ψ).app n s.1.1 else s.1.1
      naturality := fun {n₁ n₂} β => by
        apply congrArg TypeCat.ofHom; funext s
        rcases s.2 with h0 | h1
        · have h0' : J.map β s.1.2 =
              J.map (SimplexCategory.const n₂.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ false) :=
            (congrArg (J.map β) h0).trans (hJconst β false)
          change (if J.map β s.1.2 = _ then _ else _) = A.map β (if s.1.2 = _ then _ else _)
          rw [if_pos h0', if_pos h0]
          exact NatTrans.naturality_apply (φ ≫ ψ) β s.1.1
        · have h1' : J.map β s.1.2 =
              J.map (SimplexCategory.const n₂.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ true) :=
            (congrArg (J.map β) h1).trans (hJconst β true)
          change (if J.map β s.1.2 = _ then _ else A.map β s.1.1) =
            A.map β (if s.1.2 = _ then _ else s.1.1)
          rw [if_neg (fun e => hdisj (e.symm.trans h1')),
            if_neg (fun e => hdisj (e.symm.trans h1))] }
  let fstAJ : A ⊗ J ⟶ A := { app := fun _ => TypeCat.ofHom Prod.fst }
  have hcomm : u₀ ≫ φ = ends.ι ≫ (fstAJ ≫ φ) := by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
    change φ.app n (if s.1.2 = _ then (φ ≫ ψ).app n s.1.1 else s.1.1) = φ.app n s.1.1
    split_ifs
    · change (φ ≫ ψ ≫ φ).app n s.1.1 = φ.app n s.1.1
      rw [hψφ, Category.comp_id]
    · rfl
  obtain ⟨H, hHu, _⟩ := trivialFib_rlp_subcomplex hφ (A ⊗ J) ends u₀ (fstAJ ≫ φ) hcomm
  refine ssetPre_homotopy_isEquivalence φ ψ hψφ H ?_ ?_ Q
  · apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext a
    have hmem : (sliceAt A false).app n a ∈ ends.obj n :=
      Or.inl (congrArg Prod.snd (sliceAt_app false n a))
    have h1 := congrArg (fun k => k.app n ⟨(sliceAt A false).app n a, hmem⟩) hHu
    refine h1.trans ?_
    change (if ((sliceAt A false).app n a).2 = _ then _ else _) = _
    rw [if_pos (congrArg Prod.snd (sliceAt_app false n a))]; rfl
  · apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext a
    have hmem : (sliceAt A true).app n a ∈ ends.obj n :=
      Or.inr (congrArg Prod.snd (sliceAt_app true n a))
    have h1 := congrArg (fun k => k.app n ⟨(sliceAt A true).app n a, hmem⟩) hHu
    refine h1.trans ?_
    change (if ((sliceAt A true).app n a).2 = _ then _ else _) = _
    rw [if_neg (fun e => hdisj (e.symm.trans (congrArg Prod.snd (sliceAt_app true n a))))]; rfl

end M3

namespace M3B
open M12 M3
structure HornKit : Prop where
  inner : ∀ {Q : SSet.{0}} [Quasicategory Q] {n : ℕ} (k : Fin (n + 3)),
    0 < k → k < Fin.last (n + 2) →
    ∀ (F : ∀ j : Fin (n + 3), j ≠ k → Q _⦋n + 1⦌),
    (∀ (i j : Fin (n + 2)), i ≤ j →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        Q.δ i (F j.succ hj) = Q.δ j (F i.castSucc hi)) →
    ∃ w : Q _⦋n + 2⦌, ∀ (j : Fin (n + 3)) (hj : j ≠ k), Q.δ j w = F j hj
  left : ∀ {Q : SSet.{0}} [Quasicategory Q] (m : ℕ)
    (F : ∀ j : Fin (m + 3), j ≠ 0 → Q _⦋m + 1⦌),
    (∀ (i j : Fin (m + 2)), i ≤ j →
      ∀ (hi : i.castSucc ≠ 0) (hj : j.succ ≠ 0),
        Q.δ i (F j.succ hj) = Q.δ j (F i.castSucc hi)) →
    IsQuasiIso (Q.map (edge01 m).op (F (Fin.last (m + 2)) (Fin.last_pos.ne'))) →
    ∃ w : Q _⦋m + 2⦌, ∀ (j : Fin (m + 3)) (hj : j ≠ 0), Q.δ j w = F j hj
  attach : ∀ {X E : SSet.{0}} (A : X.Subcomplex) {m : ℕ} (k : Fin (m + 2)) (τ : X _⦋m + 1⦌),
    IsNonDeg τ → IsNonDeg (X.δ k τ) →
    X.δ k τ ∉ A.obj (Opposite.op ⦋m⦌) →
    ∀ (hfaces : ∀ (j : Fin (m + 2)), j ≠ k → X.δ j τ ∈ A.obj (Opposite.op ⦋m⦌))
      (f₀ : (A : SSet.{0}) ⟶ E) (w : E _⦋m + 1⦌),
    (∀ (j : Fin (m + 2)) (hj : j ≠ k),
      E.δ j w = f₀.app (Opposite.op ⦋m⦌) ⟨X.δ j τ, hfaces j hj⟩) →
    ∃ f₁ : ((A ⊔ Subcomplex.ofSimplex τ : X.Subcomplex) : SSet.{0}) ⟶ E,
      (∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ A.obj n),
        f₁.app n ⟨x, Or.inl hx⟩ = f₀.app n ⟨x, hx⟩) ∧
      f₁.app (Opposite.op ⦋m + 1⦌) ⟨τ, Or.inr (Subcomplex.mem_ofSimplex_obj τ)⟩ = w
  strictMono : ∀ {X : SSet.{0}} {r : ℕ} {y : X _⦋r⦌}, IsNonDeg y →
    ∀ {r' : ℕ} (β : ⦋r⦌ ⟶ ⦋r'⦌) (z : X _⦋r'⦌), X.map β.op z = y → StrictMono β.toOrderHom
  fin_le : ∀ {a b : ℕ} {f : Fin (a + 1) → Fin (b + 1)}, StrictMono f → a ≤ b
  fin_id : ∀ {a : ℕ} {f : Fin (a + 1) → Fin (a + 1)}, StrictMono f → ∀ t, f t = t
  mem_ofSimplex : ∀ {X : SSet.{0}} {r : ℕ} (τ : X _⦋r⦌) {m : SimplexCategoryᵒᵖ} (x : X.obj m),
    x ∈ (Subcomplex.ofSimplex τ).obj m ↔ ∃ α : m.unop ⟶ ⦋r⦌, X.map α.op τ = x

lemma strictMono_eq_δ {m : ℕ} {f : Fin (m + 1) → Fin (m + 2)} (hf : StrictMono f) :
    ∃ j : Fin (m + 2), ∀ t : Fin (m + 1), f t = j.succAbove t := by
  have hmiss : ∃ j : Fin (m + 2), ∀ t : Fin (m + 1), f t ≠ j := by
    by_contra hall
    have hsurj : Function.Surjective f := fun j => by
      by_contra hj; exact hall ⟨j, fun t ht => hj ⟨t, ht⟩⟩
    have := Fintype.card_le_of_surjective f hsurj
    simp only [Fintype.card_fin] at this; omega
  obtain ⟨j, hj⟩ := hmiss
  refine ⟨j, ?_⟩
  let g : Fin (m + 1) → Fin (m + 1) := fun t =>
    if h : (f t).val < j.val then ⟨(f t).val, by omega⟩
    else ⟨(f t).val - 1, by
      have : (f t).val < m + 2 := (f t).isLt
      have : (f t).val ≠ j.val := fun e => hj t (Fin.ext e); omega⟩
  have hfg : ∀ t, j.succAbove (g t) = f t := fun t => by
    have hne : (f t).val ≠ j.val := fun e => hj t (Fin.ext e)
    apply Fin.ext
    by_cases h : (f t).val < j.val
    · have hlt : (g t).castSucc < j :=
        Fin.lt_def.mpr (by dsimp only [g]; rw [dif_pos h]; exact h)
      rw [Fin.succAbove_of_castSucc_lt j (g t) hlt]; dsimp only [g]; rw [dif_pos h]; rfl
    · have hle : j ≤ (g t).castSucc :=
        Fin.le_def.mpr (by dsimp only [g]; rw [dif_neg h]; dsimp; omega)
      rw [Fin.succAbove_of_le_castSucc j (g t) hle]
      dsimp only [g]; rw [dif_neg h]; dsimp; omega
  have hg_sm : StrictMono g := fun a b hab => by
    have hlt : (f a).val < (f b).val := hf hab
    have ha : (f a).val ≠ j.val := fun e => hj a (Fin.ext e)
    have hb : (f b).val ≠ j.val := fun e => hj b (Fin.ext e)
    rw [Fin.lt_def]; dsimp only [g]; split_ifs <;> dsimp <;> omega
  have hg_id : ∀ t, g t = t := fun t => by
    have hinj : Function.Injective g := hg_sm.injective
    have hbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, rfl⟩
    -- simple val_ge + upper bound
    have hge : ∀ (k : ℕ) (hk : k < m + 1), k ≤ (g ⟨k, hk⟩).val := by
      intro k; induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        have := ih (Nat.lt_of_succ_lt hk)
        have : (g ⟨k, Nat.lt_of_succ_lt hk⟩).val < (g ⟨k + 1, hk⟩).val :=
          hg_sm (Fin.lt_def.mpr (Nat.lt_succ_self k))
        omega
    have hup : ∀ (c : ℕ) (hc : c ≤ m), (g ⟨m - c, by omega⟩).val ≤ m - c := by
      intro c; induction c with
      | zero => intro _; have := (g ⟨m, Nat.lt_succ_self m⟩).isLt; omega
      | succ c ih =>
        intro hc
        have := ih (Nat.le_of_succ_le hc)
        have : (g ⟨m - (c + 1), by omega⟩).val < (g ⟨m - c, by omega⟩).val :=
          hg_sm (Fin.lt_def.mpr (show m - (c + 1) < m - c by omega))
        omega
    have h1 : t.val ≤ (g t).val := hge t.val t.isLt
    have h2 : (g ⟨m - (m - t.val), by omega⟩).val ≤ m - (m - t.val) :=
      hup (m - t.val) (Nat.sub_le m t.val)
    have hsub : m - (m - t.val) = t.val := by have : t.val < m + 1 := t.isLt; omega
    have h3 : (g ⟨m - (m - t.val), by omega⟩).val = (g t).val :=
      congrArg (fun x => (g x).val) (Fin.ext hsub)
    exact Fin.ext (show (g t).val = t.val by omega)
  intro t; rw [← hfg t, hg_id t]

/-! ### 1. Gabriel-Zisman / Joyal-Tierney prism-horn extension theorem -/

def prismSub (q d : ℕ) (p : Fin (q + 2)) : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}).Subcomplex where
  obj n := { s | s.1 ∈ (Λ[q + 1, p]).obj n ∨ s.2 ∈ (∂Δ[d]).obj n }
  map α _ hs := hs.imp (fun h => (Λ[q + 1, p]).map α h) (fun h => (∂Δ[d]).map α h)

def ProdLE {a b : ℕ} (x y : Fin a × Fin b) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2
def ProdLT {a b : ℕ} (x y : Fin a × Fin b) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ x ≠ y

def IsChainMono {a b r : ℕ} (g : Fin (r + 1) → Fin a × Fin b) : Prop :=
  ∀ i j : Fin (r + 1), i ≤ j → ProdLE (g i) (g j)

def IsChainStrict {a b r : ℕ} (g : Fin (r + 1) → Fin a × Fin b) : Prop :=
  ∀ i j : Fin (r + 1), i < j → ProdLT (g i) (g j)

lemma isChainStrict_mono {a b r : ℕ} {g : Fin (r + 1) → Fin a × Fin b}
    (hg : IsChainStrict g) : IsChainMono g := fun i j hij => by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact ⟨le_refl _, le_refl _⟩
  · exact ⟨(hg i j hlt).1, (hg i j hlt).2.1⟩

lemma isChainStrict_sum_ge {a b r : ℕ} {g : Fin (r + 1) → Fin a × Fin b}
    (hg : IsChainStrict g) :
    ∀ (k : ℕ) (hk : k < r + 1), k ≤ (g ⟨k, hk⟩).1.val + (g ⟨k, hk⟩).2.val
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have ih := isChainStrict_sum_ge hg k (Nat.lt_of_succ_lt hk)
    obtain ⟨h1, h2, hne⟩ := hg ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
      (Fin.lt_def.mpr (Nat.lt_succ_self k))
    have h1' : (g ⟨k, _⟩).1.val ≤ (g ⟨k + 1, hk⟩).1.val := h1
    have h2' : (g ⟨k, _⟩).2.val ≤ (g ⟨k + 1, hk⟩).2.val := h2
    have hne' : (g ⟨k, Nat.lt_of_succ_lt hk⟩).1.val ≠ (g ⟨k + 1, hk⟩).1.val ∨
        (g ⟨k, Nat.lt_of_succ_lt hk⟩).2.val ≠ (g ⟨k + 1, hk⟩).2.val := by
      by_contra hall; push Not at hall
      exact hne (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
    omega

lemma isChainStrict_dim_le {q d r : ℕ} {g : Fin (r + 1) → Fin (q + 2) × Fin (d + 1)}
    (hg : IsChainStrict g) : r ≤ q + 1 + d := by
  have h := isChainStrict_sum_ge hg r (Nat.lt_succ_self r)
  have h1 := (g ⟨r, Nat.lt_succ_self r⟩).1.isLt
  have h2 := (g ⟨r, Nat.lt_succ_self r⟩).2.isLt
  omega

def mkPrismSimplex {q d r : ℕ} (g : Fin (r + 1) → Fin (q + 2) × Fin (d + 1))
    (hm : IsChainMono g) : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋r⦌ :=
  (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun t => (g t).1, fun _ _ h => (hm _ _ h).1⟩),
   stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun t => (g t).2, fun _ _ h => (hm _ _ h).2⟩))

def prismFn {q d r : ℕ} (s : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋r⦌) :
    Fin (r + 1) → Fin (q + 2) × Fin (d + 1) :=
  fun t => ((stdSimplex.objEquiv s.1).toOrderHom t, (stdSimplex.objEquiv s.2).toOrderHom t)

lemma prismFn_map {q d r₁ r₂ : ℕ} (α : ⦋r₁⦌ ⟶ ⦋r₂⦌)
    (s : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋r₂⦌) (t : Fin (r₁ + 1)) :
    prismFn ((Δ[q + 1] ⊗ Δ[d] : SSet.{0}).map α.op s) t = prismFn s (α.toOrderHom t) := rfl

lemma prismFn_mk {q d r : ℕ} (g : Fin (r + 1) → Fin (q + 2) × Fin (d + 1))
    {hm : IsChainMono g} : prismFn (mkPrismSimplex g hm) = g :=
  funext fun _ => Prod.ext rfl rfl

lemma prismSimplex_ext {q d r : ℕ} {s₁ s₂ : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋r⦌}
    (h : prismFn s₁ = prismFn s₂) : s₁ = s₂ := by
  apply Prod.ext
  · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext t; exact congrArg Prod.fst (congrFun h t)
  · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext t; exact congrArg Prod.snd (congrFun h t)

lemma isNonDeg_mkPrism {q d r : ℕ} (g : Fin (r + 1) → Fin (q + 2) × Fin (d + 1))
    (hg : IsChainStrict g) : IsNonDeg (mkPrismSimplex g (isChainStrict_mono hg)) := by
  intro r' hr' β z heq
  have hinj : Function.Injective β.toOrderHom := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exfalso; apply (hg i j h).2.2
      have h1 := congrFun (congrArg prismFn heq) i
      have h2 := congrFun (congrArg prismFn heq) j
      rw [prismFn_mk, prismFn_map] at h1 h2
      rw [← h1, ← h2, hij]
    · exact h
    · exfalso; apply (hg j i h).2.2
      have h1 := congrFun (congrArg prismFn heq) j
      have h2 := congrFun (congrArg prismFn heq) i
      rw [prismFn_mk, prismFn_map] at h1 h2
      rw [← h1, ← h2, hij]
  have := Fintype.card_le_of_injective β.toOrderHom hinj
  simp only [Fintype.card_fin] at this; omega

lemma factor_prism_strict {q d : ℕ} :
    ∀ (r : ℕ) (s : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋r⦌),
      ∃ (r' : ℕ) (α : ⦋r⦌ ⟶ ⦋r'⦌) (g : Fin (r' + 1) → Fin (q + 2) × Fin (d + 1))
        (hg : IsChainStrict g),
        (Δ[q + 1] ⊗ Δ[d] : SSet.{0}).map α.op (mkPrismSimplex g (isChainStrict_mono hg)) = s := by
  intro r
  induction r with
  | zero =>
    intro s
    have hms : IsChainStrict (prismFn s) := fun i j h => by
      have : i.val < 1 := i.isLt; have : j.val < 1 := j.isLt; have : i.val < j.val := h; omega
    refine ⟨0, 𝟙 ⦋0⦌, prismFn s, hms, prismSimplex_ext (prismFn_mk _ (hm := isChainStrict_mono hms))⟩
  | succ r ih =>
    intro s
    by_cases hs : IsChainStrict (prismFn s)
    · exact ⟨r + 1, 𝟙 ⦋r + 1⦌, prismFn s, hs,
        prismSimplex_ext (prismFn_mk _ (hm := isChainStrict_mono hs))⟩
    · have hadj : ∃ i : Fin (r + 1), prismFn s i.castSucc = prismFn s i.succ := by
        by_contra hno; apply hs; intro a b hab
        have h1 : (prismFn s a).1 ≤ (prismFn s b).1 :=
          (stdSimplex.objEquiv s.1).toOrderHom.monotone (le_of_lt hab)
        have h2 : (prismFn s a).2 ≤ (prismFn s b).2 :=
          (stdSimplex.objEquiv s.2).toOrderHom.monotone (le_of_lt hab)
        refine ⟨h1, h2, fun heq => ?_⟩
        let i : Fin (r + 1) := ⟨a.val, by have : b.val < r + 2 := b.isLt; have : a.val < b.val := hab; omega⟩
        apply hno ⟨i, Prod.ext
          (le_antisymm ((stdSimplex.objEquiv s.1).toOrderHom.monotone (Fin.castSucc_le_succ i))
            (le_trans ((stdSimplex.objEquiv s.1).toOrderHom.monotone (Fin.le_def.mpr hab))
              (le_of_eq (congrArg Prod.fst heq.symm))))
          (le_antisymm ((stdSimplex.objEquiv s.2).toOrderHom.monotone (Fin.castSucc_le_succ i))
            (le_trans ((stdSimplex.objEquiv s.2).toOrderHom.monotone (Fin.le_def.mpr hab))
              (le_of_eq (congrArg Prod.snd heq.symm))))⟩
      obtain ⟨i, hi⟩ := hadj
      obtain ⟨r', α', g, hg, hfac⟩ :=
        ih ((Δ[q + 1] ⊗ Δ[d] : SSet.{0}).map (SimplexCategory.δ i.castSucc).op s)
      refine ⟨r', SimplexCategory.σ i ≫ α', g, hg, ?_⟩
      rw [op_comp, Functor.map_comp_apply, hfac]
      apply prismSimplex_ext; funext t
      rw [prismFn_map, prismFn_map]
      show prismFn s (i.castSucc.succAbove (i.predAbove t)) = prismFn s t
      by_cases ht : t.val ≤ i.val
      · have h1 : t ≤ i.castSucc := Fin.le_def.mpr ht
        have hnl : t ≠ Fin.last (r + 1) := ne_of_lt (lt_of_le_of_lt h1 (Fin.castSucc_lt_last i))
        rw [Fin.predAbove_of_le_castSucc i t h1]
        by_cases hteq : t.val = i.val
        · have hp : t.castPred hnl = i := Fin.ext hteq
          have ht' : t = i.castSucc := Fin.ext hteq
          rw [hp, ht', Fin.succAbove_castSucc_self]; exact hi.symm
        · have h2 : (t.castPred hnl).castSucc < i.castSucc :=
            Fin.lt_def.mpr (show t.val < i.val by omega)
          rw [Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
      · have h1 : i.castSucc < t := Fin.lt_def.mpr (Nat.lt_of_not_le ht)
        rw [Fin.predAbove_of_castSucc_lt i t h1,
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (show i.val ≤ t.val - 1 by omega)),
          Fin.succ_pred]

lemma not_mem_prismSub_iff {q d r : ℕ} {p : Fin (q + 2)}
    (s : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋r⦌) :
    s ∉ (prismSub q d p).obj (Opposite.op ⦋r⦌) ↔
      (∀ b : Fin (q + 2), b ≠ p → ∃ t, (prismFn s t).1 = b) ∧
      (∀ a : Fin (d + 1), ∃ t, (prismFn s t).2 = a) := by
  change ¬ (s.1 ∈ (Λ[q + 1, p]).obj (Opposite.op ⦋r⦌) ∨
    s.2 ∈ (∂Δ[d]).obj (Opposite.op ⦋r⦌)) ↔ _
  rw [horn_eq_iSup, boundary_eq_iSup, Subfunctor.iSup_obj, Subfunctor.iSup_obj,
    Set.mem_iUnion, Set.mem_iUnion, not_or]
  apply and_congr
  · constructor
    · intro h b hb; by_contra hno
      apply h ⟨⟨b, hb⟩, ?_⟩
      rw [stdSimplex.mem_face_iff]
      exact fun t => Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr fun e => hno ⟨t, e⟩)
    · rintro h ⟨⟨b, hb⟩, hmem⟩
      obtain ⟨t, ht⟩ := h b hb
      rw [stdSimplex.mem_face_iff] at hmem
      exact Finset.mem_singleton.not.mp (Finset.mem_compl.mp (hmem t)) ht
  · constructor
    · intro h a; by_contra hno
      apply h ⟨a, ?_⟩
      rw [stdSimplex.mem_face_iff]
      exact fun t => Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr fun e => hno ⟨t, e⟩)
    · rintro h ⟨a, hmem⟩
      obtain ⟨t, ht⟩ := h a
      rw [stdSimplex.mem_face_iff] at hmem
      exact Finset.mem_singleton.not.mp (Finset.mem_compl.mp (hmem t)) ht

/-- Finite ambient carrier for all open non-degenerate simplices of `(Δ[q+1] ⊗ Δ[d]) \ P₀`. -/
abbrev PrismCode (q d : ℕ) :=
  Sigma fun m : Fin (q + d + 2) => Fin (m.1 + 2) → Fin (q + 2) × Fin (d + 1)

def IsPrismOpen {q d : ℕ} (p : Fin (q + 2)) (hp : p.val < q + 1) (c : PrismCode q d) : Prop :=
  IsChainStrict c.2 ∧
  (∀ b : Fin (q + 2), b ≠ p → ∃ t, (c.2 t).1 = b) ∧
  (∀ a : Fin (d + 1), ∃ t, (c.2 t).2 = a) ∧
  ∃ k : Fin (c.1.1 + 2),
    (c.2 k).1 = ⟨p.val + 1, by omega⟩ ∧
    (∀ t : Fin (c.1.1 + 2), t < k → (c.2 t).1 ≠ ⟨p.val + 1, by omega⟩) ∧
    (∀ t : Fin (c.1.1 + 2), c.2 t ≠ (p, (c.2 k).2))

noncomputable def pOpenK {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) : Fin (c.1.1 + 2) :=
  Classical.choose hc.2.2.2

lemma pOpenK_spec {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) :
    (c.2 (pOpenK hc)).1 = ⟨p.val + 1, by omega⟩ ∧
    (∀ t, t < pOpenK hc → (c.2 t).1 ≠ ⟨p.val + 1, by omega⟩) ∧
    (∀ t, c.2 t ≠ (p, (c.2 (pOpenK hc)).2)) :=
  Classical.choose_spec hc.2.2.2

lemma pOpenK_unique {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) (k' : Fin (c.1.1 + 2))
    (h1 : (c.2 k').1 = ⟨p.val + 1, by omega⟩)
    (h2 : ∀ t, t < k' → (c.2 t).1 ≠ ⟨p.val + 1, by omega⟩) :
    k' = pOpenK hc := by
  obtain ⟨hk1, hk2, _⟩ := pOpenK_spec hc
  rcases lt_trichotomy k' (pOpenK hc) with h | h | h
  · exact absurd h1 (hk2 k' h)
  · exact h
  · exact absurd hk1 (h2 _ h)

noncomputable def pOpenA {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) : Fin (d + 1) :=
  (c.2 (pOpenK hc)).2

noncomputable def pOpenRank {q d : ℕ} (p : Fin (q + 2)) (hp : p.val < q + 1)
    (c : PrismCode q d) : ℕ :=
  if hc : IsPrismOpen p hp c then c.1.1 * (d + 2) + (d - (pOpenA hc).val) else 0

noncomputable def pFillerFn {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) :
    Fin (c.1.1 + 3) → Fin (q + 2) × Fin (d + 1) :=
  fun t =>
    if hlt : t.val < (pOpenK hc).val then c.2 ⟨t.val, by have := (pOpenK hc).isLt; omega⟩
    else if t.val = (pOpenK hc).val then (p, pOpenA hc)
    else c.2 ⟨t.val - 1, by have := t.isLt; omega⟩

lemma pFillerFn_strict {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) :
    IsChainStrict (pFillerFn hc) := by
  obtain ⟨hk1, hk2, hopen⟩ := pOpenK_spec hc
  set k := pOpenK hc
  have hpre : ∀ t : Fin (c.1.1 + 2), t < k → ProdLT (c.2 t) (p, pOpenA hc) := fun t ht => by
    obtain ⟨h1, h2, _⟩ := hc.1 t k ht
    have hne1 := hk2 t ht
    have hle1 : (c.2 t).1.val ≤ p.val := by
      have : (c.2 t).1.val ≤ p.val + 1 := by rw [hk1] at h1; exact h1
      have : (c.2 t).1.val ≠ p.val + 1 := fun e => hne1 (Fin.ext e)
      omega
    exact ⟨Fin.le_def.mpr hle1, h2, hopen t⟩
  have hmid : ProdLT (p, pOpenA hc) (c.2 k) :=
    ⟨Fin.le_def.mpr (by rw [hk1]; exact Nat.le_succ p.val), le_refl _,
      fun e => by have := congrArg (fun x => x.1.val) e; simp [hk1] at this⟩
  have hpost : ∀ t : Fin (c.1.1 + 2), k ≤ t → ProdLT (p, pOpenA hc) (c.2 t) := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact hmid
    · obtain ⟨h1, h2, _⟩ := hc.1 k t hlt
      exact ⟨le_trans hmid.1 h1, le_trans hmid.2.1 h2, fun e => by
        have hle : (c.2 k).1.val ≤ p.val :=
          le_trans h1 (le_of_eq (congrArg (fun x => x.1.val) e.symm))
        rw [hk1] at hle; dsimp at hle; omega⟩
  intro i j hij
  have hijv : i.val < j.val := hij
  dsimp only [pFillerFn]
  by_cases hi1 : i.val < k.val
  · rw [dif_pos hi1]
    by_cases hj1 : j.val < k.val
    · rw [dif_pos hj1]; exact hc.1 _ _ (Fin.lt_def.mpr hijv)
    · rw [dif_neg hj1]
      by_cases hj2 : j.val = k.val
      · rw [if_pos hj2]; exact hpre _ (Fin.lt_def.mpr hi1)
      · rw [if_neg hj2]; exact hc.1 _ _ (Fin.lt_def.mpr (show i.val < j.val - 1 by omega))
  · rw [dif_neg hi1]
    by_cases hi2 : i.val = k.val
    · have hj1 : ¬ j.val < k.val := by omega
      have hj2 : ¬ j.val = k.val := by omega
      rw [if_pos hi2, dif_neg hj1, if_neg hj2]
      exact hpost _ (Fin.le_def.mpr (show k.val ≤ j.val - 1 by omega))
    · have hj1 : ¬ j.val < k.val := by omega
      have hj2 : ¬ j.val = k.val := by omega
      rw [if_neg hi2, dif_neg hj1, if_neg hj2]
      exact hc.1 _ _ (Fin.lt_def.mpr (show i.val - 1 < j.val - 1 by omega))

noncomputable def pFiller {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) :
    (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋c.1.1 + 2⦌ :=
  mkPrismSimplex (pFillerFn hc) (isChainStrict_mono (pFillerFn_strict hc))

def pSimplex {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) :
    (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋c.1.1 + 1⦌ :=
  mkPrismSimplex c.2 (isChainStrict_mono hc.1)

lemma pFillerFn_succAbove_k {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) (t : Fin (c.1.1 + 2)) :
    pFillerFn hc ((pOpenK hc).castSucc.succAbove t) = c.2 t := by
  dsimp only [pFillerFn]
  by_cases ht : t.val < (pOpenK hc).val
  · have hlt : t.castSucc < (pOpenK hc).castSucc := Fin.lt_def.mpr ht
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    change (if hlt : t.val < (pOpenK hc).val then _ else _) = _
    rw [dif_pos ht]; rfl
  · have hle : (pOpenK hc).castSucc ≤ t.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt ht)
    rw [Fin.succAbove_of_le_castSucc _ _ hle,
      dif_neg (by simp only [Fin.val_succ]; omega),
      if_neg (by simp only [Fin.val_succ]; omega)]
    congr 1

lemma pFiller_δ {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) (j : Fin (c.1.1 + 3)) (t : Fin (c.1.1 + 2)) :
    prismFn ((Δ[q + 1] ⊗ Δ[d] : SSet.{0}).δ j (pFiller hc)) t =
      pFillerFn hc (j.succAbove t) :=
  rfl

lemma pFiller_δ_k {q d : ℕ} {p : Fin (q + 2)} {hp : p.val < q + 1}
    {c : PrismCode q d} (hc : IsPrismOpen p hp c) :
    (Δ[q + 1] ⊗ Δ[d] : SSet.{0}).δ (pOpenK hc).castSucc (pFiller hc) = pSimplex hc := by
  apply prismSimplex_ext; funext t
  exact (pFiller_δ hc (pOpenK hc).castSucc t).trans
    ((pFillerFn_succAbove_k hc t).trans (congrFun (prismFn_mk c.2) t).symm)

/-- Classification of every strictly increasing simplex outside `prismSub q d p` (for `(q,d)≠(0,0)`):
it is EITHER `pSimplex hc` (open) OR `pFiller hc` (filler) for some `IsPrismOpen p hp c`! -/
lemma prism_classify {q d : ℕ} {p : Fin (q + 2)} (hp : p.val < q + 1) (hqd : q ≠ 0 ∨ d ≠ 0)
    {r : ℕ} (g : Fin (r + 1) → Fin (q + 2) × Fin (d + 1)) (hg : IsChainStrict g)
    (hhit1 : ∀ b : Fin (q + 2), b ≠ p → ∃ t, (g t).1 = b)
    (hhit2 : ∀ a : Fin (d + 1), ∃ t, (g t).2 = a) :
    (∃ (c : PrismCode q d) (_ : IsPrismOpen p hp c) (hr : c.1.1 + 1 = r),
      ∀ (t : Fin (c.1.1 + 2)), c.2 t = g ⟨t.val, by omega⟩) ∨
    (∃ (c : PrismCode q d) (hc : IsPrismOpen p hp c) (hr : c.1.1 + 2 = r),
      ∀ (t : Fin (c.1.1 + 3)), pFillerFn hc t = g ⟨t.val, by omega⟩) := by
  have hr_le : r ≤ q + 1 + d := isChainStrict_dim_le hg
  let p1 : Fin (q + 2) := ⟨p.val + 1, by omega⟩
  have hp1_ne : p1 ≠ p := fun e => by have := congrArg Fin.val e; dsimp [p1] at this; omega
  have hex_k : ∃ kv : ℕ, ∃ hkv : kv < r + 1, (g ⟨kv, hkv⟩).1 = p1 := by
    obtain ⟨t, ht⟩ := hhit1 p1 hp1_ne; exact ⟨t.val, t.isLt, ht⟩
  let kv := Nat.find hex_k
  obtain ⟨hkv, hgk⟩ := Nat.find_spec hex_k
  let k : Fin (r + 1) := ⟨kv, hkv⟩
  have hk_min : ∀ t : Fin (r + 1), t < k → (g t).1 ≠ p1 := fun t ht he =>
    Nat.find_min hex_k ht ⟨t.isLt, he⟩
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    rcases hqd with hq | hd
    · have : ∃ b₁ b₂ : Fin (q + 2), b₁ ≠ p ∧ b₂ ≠ p ∧ b₁ ≠ b₂ := by
        by_cases hp0 : p.val = 0
        · exact ⟨⟨1, show 1 < q + 2 by omega⟩, ⟨2, show 2 < q + 2 by omega⟩,
            fun e => by have : 1 = p.val := congrArg Fin.val e; omega,
            fun e => by have : 2 = p.val := congrArg Fin.val e; omega,
            fun e => by have : (1 : ℕ) = 2 := congrArg Fin.val e; omega⟩
        · by_cases hp1' : p.val = 1
          · exact ⟨⟨0, show 0 < q + 2 by omega⟩, ⟨2, show 2 < q + 2 by omega⟩,
              fun e => by have : 0 = p.val := congrArg Fin.val e; omega,
              fun e => by have : 2 = p.val := congrArg Fin.val e; omega,
              fun e => by have : (0 : ℕ) = 2 := congrArg Fin.val e; omega⟩
          · exact ⟨⟨0, show 0 < q + 2 by omega⟩, ⟨1, show 1 < q + 2 by omega⟩,
              fun e => by have : 0 = p.val := congrArg Fin.val e; omega,
              fun e => by have : 1 = p.val := congrArg Fin.val e; omega,
              fun e => by have : (0 : ℕ) = 1 := congrArg Fin.val e; omega⟩
      obtain ⟨b₁, b₂, hb₁, hb₂, hne⟩ := this
      obtain ⟨t₁, ht₁⟩ := hhit1 b₁ hb₁
      obtain ⟨t₂, ht₂⟩ := hhit1 b₂ hb₂
      have : t₁ = t₂ := Fin.ext (by have : t₁.val < r + 1 := t₁.isLt; have : t₂.val < r + 1 := t₂.isLt; omega)
      exact hne (ht₁.symm.trans ((congrArg (fun t => (g t).1) this).trans ht₂))
    · obtain ⟨t₁, ht₁⟩ := hhit2 ⟨0, by omega⟩
      obtain ⟨t₂, ht₂⟩ := hhit2 ⟨1, by omega⟩
      have : t₁ = t₂ := Fin.ext (by have : t₁.val < r + 1 := t₁.isLt; have : t₂.val < r + 1 := t₂.isLt; omega)
      have := ht₁.symm.trans ((congrArg (fun t => (g t).2) this).trans ht₂)
      exact absurd (congrArg Fin.val this) (by simp)
  by_cases hopen : ∀ t : Fin (r + 1), g t ≠ (p, (g k).2)
  · left
    let m : Fin (q + d + 2) := ⟨r - 1, by omega⟩
    have hmval : m.1 = r - 1 := rfl
    let c : PrismCode q d := ⟨m, fun t => g ⟨t.val, show t.val < r + 1 by
      have : t.val < m.1 + 2 := t.isLt; omega⟩⟩
    have hc : IsPrismOpen p hp c :=
      ⟨fun i j hij => hg _ _ (Fin.lt_def.mpr hij),
       fun b hb => let ⟨t, ht⟩ := hhit1 b hb
         ⟨⟨t.val, show t.val < m.1 + 2 by have : t.val < r + 1 := t.isLt; omega⟩, ht⟩,
       fun a => let ⟨t, ht⟩ := hhit2 a
         ⟨⟨t.val, show t.val < m.1 + 2 by have : t.val < r + 1 := t.isLt; omega⟩, ht⟩,
       ⟨kv, show kv < m.1 + 2 by omega⟩, hgk,
       fun t ht => hk_min ⟨t.val, by have : t.val < m.1 + 2 := t.isLt; omega⟩ (Fin.lt_def.mpr ht),
       fun t => hopen ⟨t.val, by have : t.val < m.1 + 2 := t.isLt; omega⟩⟩
    exact ⟨c, hc, by dsimp [c]; omega, fun _ => rfl⟩
  · right
    push Not at hopen
    obtain ⟨t₀, ht₀⟩ := hopen
    have ht₀_lt : t₀ < k := by
      by_contra hge
      have hle : k ≤ t₀ := le_of_not_gt hge
      have h1 : (g k).1 ≤ (g t₀).1 := (isChainStrict_mono hg k t₀ hle).1
      rw [hgk, ht₀] at h1
      have : p.val + 1 ≤ p.val := h1; omega
    have ht₀_adj : t₀.val + 1 = k.val := by
      by_contra hne
      have hmid : t₀.val + 1 < k.val := by have : t₀.val < k.val := ht₀_lt; omega
      let u : Fin (r + 1) := ⟨t₀.val + 1, by omega⟩
      obtain ⟨ha1, ha2, hane⟩ := hg t₀ u (Fin.lt_def.mpr (Nat.lt_succ_self _))
      obtain ⟨hb1, hb2, _⟩ := hg u k (Fin.lt_def.mpr hmid)
      rw [ht₀] at ha1 ha2 hane
      rw [hgk] at hb1
      have hu2 : (g u).2 = (g k).2 := Fin.ext (by
        have : (g k).2.val ≤ (g u).2.val := ha2
        have : (g u).2.val ≤ (g k).2.val := hb2; omega)
      have hu1_ne : (g u).1 ≠ p1 := hk_min u (Fin.lt_def.mpr hmid)
      have hu1 : (g u).1 = p := Fin.ext (by
        have : p.val ≤ (g u).1.val := ha1
        have : (g u).1.val ≤ p.val + 1 := hb1
        have : (g u).1.val ≠ p.val + 1 := fun e => hu1_ne (Fin.ext e); omega)
      have hgu : (p, (g k).2) = g u := Prod.ext hu1.symm hu2.symm
      exact hane hgu
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt2
      have hr1 : r = 1 := by omega
      have hkv_lt : k.val < r + 1 := k.isLt
      have ht0v : t₀.val = 0 := by omega
      have hkv1 : k.val = 1 := by omega
      rcases hqd with hq | hd
      · have hex_b : ∃ b : Fin (q + 2), b ≠ p ∧ b ≠ p1 := by
          by_cases hp0 : p.val = 0
          · exact ⟨⟨2, by omega⟩,
              fun e => by have := congrArg Fin.val e; dsimp at this; omega,
              fun e => by have := congrArg Fin.val e; dsimp [p1] at this; omega⟩
          · exact ⟨⟨0, by omega⟩,
              fun e => by have := congrArg Fin.val e; dsimp at this; omega,
              fun e => by have := congrArg Fin.val e; dsimp [p1] at this; omega⟩
        obtain ⟨b, hbp, hbp1⟩ := hex_b
        obtain ⟨t, ht⟩ := hhit1 b hbp
        by_cases htz : t.val = 0
        · have : t = t₀ := Fin.ext (by omega)
          rw [this, ht₀] at ht; exact hbp ht.symm
        · have : t = k := Fin.ext (by have : t.val < r + 1 := t.isLt; omega)
          rw [this, hgk] at ht; exact hbp1 ht.symm
      · have hex_a : ∃ a : Fin (d + 1), a ≠ (g k).2 := by
          by_cases ha0 : (g k).2.val = 0
          · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; dsimp at this; omega⟩
        obtain ⟨a, hane⟩ := hex_a
        obtain ⟨t, ht⟩ := hhit2 a
        by_cases htz : t.val = 0
        · have : t = t₀ := Fin.ext (by omega)
          rw [this, ht₀] at ht; exact hane ht.symm
        · have : t = k := Fin.ext (by have : t.val < r + 1 := t.isLt; omega)
          rw [this] at ht; exact hane ht.symm
    let m : Fin (q + d + 2) := ⟨r - 2, by omega⟩
    have hmval : m.1 = r - 2 := rfl
    let del : Fin (m.1 + 2) → Fin (r + 1) := fun t =>
      if t.val < t₀.val then ⟨t.val, by have : t.val < m.1 + 2 := t.isLt; omega⟩
      else ⟨t.val + 1, by have : t.val < m.1 + 2 := t.isLt; omega⟩
    have hdel_sm : StrictMono del := fun i j hij => by
      have hijv : i.val < j.val := hij
      rw [Fin.lt_def]; dsimp only [del]; split_ifs <;> dsimp <;> omega
    let c : PrismCode q d := ⟨m, fun t => g (del t)⟩
    let kc : Fin (m.1 + 2) := ⟨t₀.val, by have : k.val < r + 1 := k.isLt; omega⟩
    have hdel_kc : del kc = k := by
      dsimp only [del, kc]; rw [if_neg (lt_irrefl _)]; exact Fin.ext ht₀_adj
    have hc : IsPrismOpen p hp c := by
      refine ⟨fun i j hij => hg _ _ (hdel_sm hij), ?_, ?_, kc, ?_, ?_, ?_⟩
      · intro b hb
        obtain ⟨t, ht⟩ := hhit1 b hb
        have hne0 : t ≠ t₀ := fun e => hb (by rw [← ht, e, ht₀])
        by_cases hlt : t.val < t₀.val
        · refine ⟨⟨t.val, show t.val < m.1 + 2 by
            have : t₀.val < k.val := ht₀_lt; have : k.val < r + 1 := k.isLt; omega⟩, ?_⟩
          dsimp only [c, del]; rw [if_pos hlt]; exact ht
        · have hgt : t₀.val < t.val := by have : t.val ≠ t₀.val := fun e => hne0 (Fin.ext e); omega
          refine ⟨⟨t.val - 1, show t.val - 1 < m.1 + 2 by have : t.val < r + 1 := t.isLt; omega⟩, ?_⟩
          dsimp only [c, del]; rw [if_neg (show ¬ t.val - 1 < t₀.val by omega)]
          exact congrArg (fun s => (g s).1) (Fin.ext (show t.val - 1 + 1 = t.val by omega)) |>.trans ht
      · intro a
        obtain ⟨t, ht⟩ := hhit2 a
        by_cases hte : t = t₀
        · exact ⟨kc, by dsimp [c]; rw [hdel_kc]; rw [hte, ht₀] at ht; exact ht⟩
        · by_cases hlt : t.val < t₀.val
          · refine ⟨⟨t.val, show t.val < m.1 + 2 by
              have : t₀.val < k.val := ht₀_lt; have : k.val < r + 1 := k.isLt; omega⟩, ?_⟩
            dsimp only [c, del]; rw [if_pos hlt]; exact ht
          · have hgt : t₀.val < t.val := by have : t.val ≠ t₀.val := fun e => hte (Fin.ext e); omega
            refine ⟨⟨t.val - 1, show t.val - 1 < m.1 + 2 by have : t.val < r + 1 := t.isLt; omega⟩, ?_⟩
            dsimp only [c, del]; rw [if_neg (show ¬ t.val - 1 < t₀.val by omega)]
            exact congrArg (fun s => (g s).2) (Fin.ext (show t.val - 1 + 1 = t.val by omega)) |>.trans ht
      · dsimp [c]; rw [hdel_kc]; exact hgk
      · intro t ht
        have : del t < k := by rw [← hdel_kc]; exact hdel_sm ht
        exact hk_min (del t) this
      · intro t heq
        have hne0 : del t ≠ t₀ := by
          dsimp only [del]; split_ifs with h <;> intro e <;>
            (have := congrArg Fin.val e; dsimp at this; omega)
        have hge : g (del t) = g t₀ := by
          dsimp [c] at heq; rw [hdel_kc] at heq; exact heq.trans ht₀.symm
        rcases lt_trichotomy (del t) t₀ with h | h | h
        · exact (hg _ _ h).2.2 hge
        · exact hne0 h
        · exact (hg _ _ h).2.2 hge.symm
    have hkc_eq : pOpenK hc = kc := (pOpenK_unique hc kc
      (by dsimp [c]; rw [hdel_kc]; exact hgk)
      (fun t ht => hk_min (del t) (hdel_kc ▸ hdel_sm ht))).symm
    refine ⟨c, hc, by dsimp [c, m]; omega, fun t => ?_⟩
    dsimp only [pFillerFn, pOpenA]
    have hkcv : (pOpenK hc).val = t₀.val := by rw [hkc_eq]
    by_cases h1 : t.val < (pOpenK hc).val
    · rw [dif_pos h1]; dsimp [c, del]; rw [if_pos (show t.val < t₀.val by omega)]
    · rw [dif_neg h1]
      by_cases h2 : t.val = (pOpenK hc).val
      · rw [if_pos h2, hkc_eq]; dsimp [c]; rw [hdel_kc, ← ht₀]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [if_neg h2]; dsimp [c, del]; rw [if_neg (show ¬ t.val - 1 < t₀.val by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)

/-- Crucial rank-drop lemma: every face `j ≠ k` of `pFiller hc` is either in `prismSub q d p`,
or equals `pFiller hc'` with `rank c' < rank c`, or equals `pSimplex hc'` with `rank c' < rank c`. -/
lemma pFiller_face_rank {q d : ℕ} {p : Fin (q + 2)} (hp : p.val < q + 1) (hqd : q ≠ 0 ∨ d ≠ 0)
    {c : PrismCode q d} (hc : IsPrismOpen p hp c)
    (j : Fin (c.1.1 + 3)) (hj : j ≠ (pOpenK hc).castSucc) :
    let u := (Δ[q + 1] ⊗ Δ[d] : SSet.{0}).δ j (pFiller hc)
    u ∈ (prismSub q d p).obj (Opposite.op ⦋c.1.1 + 1⦌) ∨
    (∃ (c' : PrismCode q d) (hc' : IsPrismOpen p hp c'),
      pOpenRank p hp c' < pOpenRank p hp c ∧
      u ∈ (Subcomplex.ofSimplex (pFiller hc')).obj (Opposite.op ⦋c.1.1 + 1⦌)) := by
  intro u
  by_cases hmem : u ∈ (prismSub q d p).obj (Opposite.op ⦋c.1.1 + 1⦌)
  · exact Or.inl hmem
  · right
    obtain ⟨hhit1, hhit2⟩ := (not_mem_prismSub_iff u).mp hmem
    have hufn : ∀ t : Fin (c.1.1 + 2), prismFn u t = pFillerFn hc (j.succAbove t) :=
      pFiller_δ hc j
    have hu_strict : IsChainStrict (prismFn u) := fun a b hab => by
      rw [hufn a, hufn b]
      exact pFillerFn_strict hc _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab)
    rcases prism_classify hp hqd (prismFn u) hu_strict hhit1 hhit2 with
      ⟨c', hc', hr, hfn⟩ | ⟨c', hc', hr, hfn⟩
    · -- `u = pSimplex hc'` with `c'.1.1 = c.1.1`
      have hmeq : c'.1.1 = c.1.1 := by omega
      have hlt_a : (pOpenA hc).val < (pOpenA hc').val := by
        obtain ⟨hk1, hk2, _⟩ := pOpenK_spec hc
        obtain ⟨hk1', hk2', hopen'⟩ := pOpenK_spec hc'
        set k := pOpenK hc
        set k' := pOpenK hc'
        let p1 : Fin (q + 2) := ⟨p.val + 1, by omega⟩
        -- First note `pFillerFn hc k.castSucc = (p, pOpenA hc)` and `pFillerFn hc k.succ = (p1, pOpenA hc)`
        have hfk0 : pFillerFn hc k.castSucc = (p, pOpenA hc) := by
          dsimp only [pFillerFn, Fin.val_castSucc]; rw [dif_neg (lt_irrefl _), if_pos rfl]
        have hfk1 : pFillerFn hc k.succ = (p1, pOpenA hc) := by
          dsimp only [pFillerFn, Fin.val_succ]
          rw [dif_neg (by omega), if_neg (by omega)]
          exact Prod.ext hk1 rfl
        have hfk_lt : ∀ s : Fin (c.1.1 + 3), s.val ≤ k.val → (pFillerFn hc s).1 ≠ p1 := by
          intro s hs
          dsimp [pFillerFn]
          by_cases h1 : s.val < k.val
          · rw [dif_pos h1]; exact hk2 ⟨s.val, by have := k.isLt; omega⟩ (Fin.lt_def.mpr h1)
          · rw [dif_neg h1, if_pos (by omega)]
            intro e; have := congrArg Fin.val e; dsimp [p1] at this; omega
        -- `k.castSucc` is in the image of `j.succAbove` since `j ≠ k.castSucc`
        have hex0 : ∃ t₀ : Fin (c'.1.1 + 2), c'.2 t₀ = (p, pOpenA hc) := by
          by_cases hjk : k.val < j.val
          · let kt : Fin (c.1.1 + 2) := ⟨k.val, by have := k.isLt; omega⟩
            refine ⟨⟨k.val, by have := k.isLt; omega⟩, ?_⟩
            rw [hfn, hufn, Fin.succAbove_of_castSucc_lt j kt
              (Fin.lt_def.mpr (show kt.val < j.val from hjk))]; exact hfk0
          · have hgt : j.val < k.val := by
              have : j.val ≠ k.val := fun e => hj (Fin.ext e); omega
            let kt : Fin (c.1.1 + 2) := ⟨k.val - 1, by have := k.isLt; omega⟩
            refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, ?_⟩
            rw [hfn, hufn, Fin.succAbove_of_le_castSucc j kt
              (Fin.le_def.mpr (show j.val ≤ kt.val by dsimp [kt]; omega))]
            exact congrArg (pFillerFn hc) (Fin.ext (show k.val - 1 + 1 = k.val by omega)) |>.trans hfk0
        obtain ⟨t₀, ht₀⟩ := hex0
        let k'u : Fin (c.1.1 + 2) := ⟨k'.val, by have := k'.isLt; omega⟩
        have hs'1 : (pFillerFn hc (j.succAbove k'u)).1 = p1 := by
          rw [← hufn, ← hfn]; exact hk1'
        have hs'_ge : k.val + 1 ≤ (j.succAbove k'u).val := by
          by_contra hlt; exact hfk_lt _ (by omega) hs'1
        rcases eq_or_lt_of_le hs'_ge with heq_s | hgt_s
        · exfalso
          have hs_eq : j.succAbove k'u = k.succ := Fin.ext heq_s.symm
          have ha_eq : pOpenA hc' = pOpenA hc := by
            show (c'.2 k').2 = pOpenA hc
            rw [hfn, hufn, hs_eq, hfk1]
          exact hopen' t₀ (ht₀.trans (Prod.ext rfl ha_eq.symm))
        · have hlt_f := pFillerFn_strict hc k.succ (j.succAbove k'u) (Fin.lt_def.mpr hgt_s)
          have hfeq : pFillerFn hc (j.succAbove k'u) = (p1, pOpenA hc') := by
            rw [← hufn, ← hfn]; exact Prod.ext hk1' rfl
          rw [hfk1, hfeq] at hlt_f
          have hle2 : (pOpenA hc).val ≤ (pOpenA hc').val := hlt_f.2.1
          have hne2 : (pOpenA hc).val ≠ (pOpenA hc').val :=
            fun e => hlt_f.2.2 (Prod.ext rfl (Fin.ext e))
          omega
      refine ⟨c', hc', ?_, ?_⟩
      · simp only [pOpenRank, dif_pos hc, dif_pos hc', hmeq]
        have : (pOpenA hc').val < d + 1 := (pOpenA hc').isLt; omega
      · let iso : ⦋c.1.1 + 1⦌ ⟶ ⦋c'.1.1 + 1⦌ :=
          SimplexCategory.Hom.mk ⟨fun t => ⟨t.val, show t.val < c'.1.1 + 2 by
            have : t.val < c.1.1 + 2 := t.isLt; omega⟩, fun _ _ h => h⟩
        have hu_eq : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}).map iso.op (pSimplex hc') = u := by
          apply prismSimplex_ext; funext t
          exact (congrFun (@prismFn_mk q d (c'.1.1 + 1) c'.2 (isChainStrict_mono hc'.1))
              (iso.toOrderHom t)).trans
            (hfn ⟨t.val, by have : t.val < c.1.1 + 2 := t.isLt; omega⟩)
        rw [← hu_eq, ← pFiller_δ_k hc']
        exact (Subcomplex.ofSimplex (pFiller hc')).map iso.op
          ((Subcomplex.ofSimplex (pFiller hc')).map (SimplexCategory.δ _).op
            (Subcomplex.mem_ofSimplex_obj _))
    · have hmlt : c'.1.1 + 1 = c.1.1 := by omega
      refine ⟨c', hc', ?_, ?_⟩
      · simp only [pOpenRank, dif_pos hc, dif_pos hc', ← hmlt]
        have := (pOpenA hc).isLt; have := (pOpenA hc').isLt
        rw [Nat.add_mul, Nat.one_mul]; omega
      · let iso : ⦋c.1.1 + 1⦌ ⟶ ⦋c'.1.1 + 2⦌ :=
          SimplexCategory.Hom.mk ⟨fun t => ⟨t.val, show t.val < c'.1.1 + 3 by
            have : t.val < c.1.1 + 2 := t.isLt; omega⟩, fun _ _ h => h⟩
        have hu_eq : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}).map iso.op (pFiller hc') = u := by
          apply prismSimplex_ext; funext t
          exact (congrFun (@prismFn_mk q d (c'.1.1 + 2) (pFillerFn hc')
              (isChainStrict_mono (pFillerFn_strict hc'))) (iso.toOrderHom t)).trans
            (hfn ⟨t.val, by have : t.val < c.1.1 + 2 := t.isLt; omega⟩)
        rw [← hu_eq]
        exact (Subcomplex.ofSimplex (pFiller hc')).map iso.op (Subcomplex.mem_ofSimplex_obj _)

def prismEdge01 (q d : ℕ) : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) _⦋1⦌ :=
  mkPrismSimplex (fun t => (⟨t.val, show t.val < q + 2 by have : t.val < 2 := t.isLt; omega⟩, 0))
    (fun _ _ h => ⟨h, le_refl _⟩)

lemma prismEdge01_mem (q d : ℕ) (hqd : q ≠ 0 ∨ d ≠ 0) :
    prismEdge01 q d ∈ (prismSub q d 0).obj (Opposite.op ⦋1⦌) := by
  by_contra hnot
  obtain ⟨hh1, hh2⟩ := (not_mem_prismSub_iff (prismEdge01 q d)).mp hnot
  have hfn : ∀ t : Fin 2, prismFn (prismEdge01 q d) t =
      (⟨t.val, show t.val < q + 2 by have : t.val < 2 := t.isLt; omega⟩, (0 : Fin (d + 1))) :=
    fun _ => rfl
  rcases hqd with hq | hd
  · obtain ⟨t, ht⟩ := hh1 ⟨2, show 2 < q + 2 by omega⟩
      (fun e => by have : (2 : ℕ) = 0 := congrArg Fin.val e; omega)
    have ht' := (congrArg Prod.fst (hfn t)).symm.trans ht
    have : t.val = 2 := congrArg Fin.val ht'
    have : t.val < 2 := t.isLt; omega
  · obtain ⟨t, ht⟩ := hh2 ⟨1, show 1 < d + 1 by omega⟩
    have ht' := (congrArg Prod.snd (hfn t)).symm.trans ht
    have : (0 : ℕ) = 1 := congrArg Fin.val ht'; omega

/-- Full Gabriel-Zisman / Joyal-Tierney prism-horn extension theorem: works simultaneously for
all inner horns (`0 < p < q + 1`) AND all special left horns (`p = 0`). -/
theorem prism_horn_extend (kit : HornKit) {E : SSet.{0}} [Quasicategory E]
    (q d : ℕ) (p : Fin (q + 2)) (hp : p.val < q + 1) (hqd : q ≠ 0 ∨ d ≠ 0)
    (f₀ : ((prismSub q d p) : SSet.{0}) ⟶ E)
    (hspecial : ∀ (hp0 : p = 0),
      IsQuasiIso (f₀.app (Opposite.op ⦋1⦌) ⟨prismEdge01 q d, hp0 ▸ prismEdge01_mem q d hqd⟩)) :
    ∃ f : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) ⟶ E, (prismSub q d p).ι ≫ f = f₀ := by
  let X : SSet.{0} := Δ[q + 1] ⊗ Δ[d]
  let P₀ : X.Subcomplex := prismSub q d p
  let allOpen : Finset (PrismCode q d) := Finset.univ.filter (IsPrismOpen p hp)
  have hmemAll : ∀ c, c ∈ allOpen ↔ IsPrismOpen p hp c := fun c => by
    simp [allOpen]
  let subOf : Finset (PrismCode q d) → X.Subcomplex := fun S =>
    P₀ ⊔ ⨆ c : { x // x ∈ S ∧ IsPrismOpen p hp x }, Subcomplex.ofSimplex (pFiller c.2.2)
  have hstep : ∀ (rem : ℕ) (S : Finset (PrismCode q d)),
      S ⊆ allOpen → (allOpen \ S).card = rem →
      (∀ x ∈ S, ∀ y ∈ allOpen, y ∉ S → pOpenRank p hp x ≤ pOpenRank p hp y) →
      ∀ (fS : (subOf S : SSet.{0}) ⟶ E),
      (∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ P₀.obj n),
        fS.app n ⟨x, Or.inl hx⟩ = f₀.app n ⟨x, hx⟩) →
      ∃ fAll : (subOf allOpen : SSet.{0}) ⟶ E,
        ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ P₀.obj n),
          fAll.app n ⟨x, Or.inl hx⟩ = f₀.app n ⟨x, hx⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro S hsub hcard _ fS hfS
      have hSeq : S = allOpen := by
        apply Finset.Subset.antisymm hsub
        intro x hx; by_contra hnx
        have : x ∈ allOpen \ S := Finset.mem_sdiff.mpr ⟨hx, hnx⟩
        exact (Finset.card_eq_zero.mp hcard ▸ this : x ∈ (∅ : Finset _)) |> Finset.notMem_empty x
      subst hSeq; exact ⟨fS, hfS⟩
    | succ rem ih =>
      intro S hsub hcard hlow fS hfS
      have hne : (allOpen \ S).Nonempty :=
        Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos rem)
      obtain ⟨c, hc_sd, hc_min⟩ := Finset.exists_min_image (allOpen \ S) (pOpenRank p hp) hne
      obtain ⟨hc_all, hc_notS⟩ := Finset.mem_sdiff.mp hc_sd
      have hc : IsPrismOpen p hp c := (hmemAll c).mp hc_all
      let A := subOf S
      let τ : X _⦋c.1.1 + 2⦌ := pFiller hc
      let k : Fin (c.1.1 + 3) := (pOpenK hc).castSucc
      have hτ_nd : IsNonDeg τ := isNonDeg_mkPrism _ (pFillerFn_strict hc)
      have hσ_eq : X.δ k τ = pSimplex hc := pFiller_δ_k hc
      have hσ_nd : IsNonDeg (X.δ k τ) := by
        rw [hσ_eq]; exact isNonDeg_mkPrism _ hc.1
      -- Show `X.δ k τ ∉ A`
      have hσ_not : X.δ k τ ∉ A.obj (Opposite.op ⦋c.1.1 + 1⦌) := by
        rw [hσ_eq]
        have hpf : prismFn (pSimplex hc) = c.2 := prismFn_mk _
        rintro (hP | hU)
        · exact (not_mem_prismSub_iff (pSimplex hc)).mpr (by rw [hpf]; exact ⟨hc.2.1, hc.2.2.1⟩) hP
        · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU
          obtain ⟨⟨c', hc'S, hc'⟩, hmem'⟩ := hU
          obtain ⟨α, hα⟩ := (kit.mem_ofSimplex (pFiller hc') _).mp hmem'
          have hsm : StrictMono α.toOrderHom :=
            kit.strictMono (isNonDeg_mkPrism _ hc.1) α (pFiller hc') hα
          have hdim_le : c.1.1 + 1 ≤ c'.1.1 + 2 := kit.fin_le hsm
          have hrk_le : pOpenRank p hp c' ≤ pOpenRank p hp c := hlow c' hc'S c hc_all hc_notS
          have hne_cc' : c ≠ c' := fun e => hc_notS (e ▸ hc'S)
          by_cases hlt_m : c.1.1 < c'.1.1
          · simp only [pOpenRank, dif_pos hc, dif_pos hc'] at hrk_le
            have : (c.1.1 + 1) * (d + 2) ≤ c'.1.1 * (d + 2) :=
              Nat.mul_le_mul_right _ hlt_m
            rw [Nat.add_mul, Nat.one_mul] at this
            have := (pOpenA hc).isLt; have := (pOpenA hc').isLt; omega
          · by_cases heq_m : c.1.1 = c'.1.1
            · have hff' : prismFn (pFiller hc') = pFillerFn hc' := prismFn_mk _
              let αf : Fin (c'.1.1 + 2) → Fin (c'.1.1 + 3) :=
                fun t => α.toOrderHom ⟨t.val, show t.val < c.1.1 + 2 by
                  have : t.val < c'.1.1 + 2 := t.isLt; omega⟩
              have hαf_sm : StrictMono αf := fun a b hab => hsm (Fin.lt_def.mpr hab)
              obtain ⟨j, hj_eq⟩ := strictMono_eq_δ hαf_sm
              have hval : ∀ t : Fin (c'.1.1 + 2),
                  pFillerFn hc' (j.succAbove t) =
                    c.2 ⟨t.val, show t.val < c.1.1 + 2 by
                      have : t.val < c'.1.1 + 2 := t.isLt; omega⟩ := fun t => by
                rw [← hj_eq t]
                have h1 := congrFun (congrArg prismFn hα)
                  ⟨t.val, show t.val < c.1.1 + 2 by have : t.val < c'.1.1 + 2 := t.isLt; omega⟩
                exact (congrFun hff' _).symm.trans (h1.trans (congrFun hpf _))
              by_cases hjk : j = (pOpenK hc').castSucc
              · have hce : c = c' := by
                  have hval' : ∀ t : Fin (c'.1.1 + 2),
                      c'.2 t = c.2 ⟨t.val, by have : t.val < c'.1.1 + 2 := t.isLt; omega⟩ :=
                    fun t => (pFillerFn_succAbove_k hc' t).symm.trans (hjk ▸ hval t)
                  cases c with | mk mc fc =>
                  cases c' with | mk mc' fc' =>
                  dsimp at heq_m hval'
                  have hmc : mc = mc' := Fin.ext heq_m
                  subst hmc; congr 1; funext t; exact (hval' t).symm
                exact hne_cc' hce
              · obtain ⟨hk1, hk2, hopen⟩ := pOpenK_spec hc
                obtain ⟨hk1', hk2', _⟩ := pOpenK_spec hc'
                let p1 : Fin (q + 2) := ⟨p.val + 1, by omega⟩
                have hfk0 : pFillerFn hc' (pOpenK hc').castSucc = (p, pOpenA hc') := by
                  dsimp only [pFillerFn, Fin.val_castSucc]; rw [dif_neg (lt_irrefl _), if_pos rfl]
                have hfk1 : pFillerFn hc' (pOpenK hc').succ = (p1, pOpenA hc') := by
                  dsimp only [pFillerFn, Fin.val_succ]
                  rw [dif_neg (by omega), if_neg (by omega)]
                  exact Prod.ext hk1' rfl
                have hfk_lt : ∀ s : Fin (c'.1.1 + 3), s.val ≤ (pOpenK hc').val →
                    (pFillerFn hc' s).1 ≠ p1 := fun s hs => by
                  dsimp [pFillerFn]
                  by_cases h1 : s.val < (pOpenK hc').val
                  · rw [dif_pos h1]
                    exact hk2' ⟨s.val, by have := (pOpenK hc').isLt; omega⟩ (Fin.lt_def.mpr h1)
                  · rw [dif_neg h1, if_pos (by omega)]
                    intro e; have := congrArg Fin.val e; dsimp [p1] at this; omega
                have hex0 : ∃ t₀ : Fin (c.1.1 + 2), c.2 t₀ = (p, pOpenA hc') := by
                  by_cases hjl : (pOpenK hc').val < j.val
                  · let kt : Fin (c'.1.1 + 2) := ⟨(pOpenK hc').val, by have := (pOpenK hc').isLt; omega⟩
                    refine ⟨⟨(pOpenK hc').val, by have := (pOpenK hc').isLt; omega⟩, ?_⟩
                    rw [← hval kt, Fin.succAbove_of_castSucc_lt j kt
                      (Fin.lt_def.mpr (show kt.val < j.val from hjl))]
                    exact hfk0
                  · have : j.val < (pOpenK hc').val := by
                      have : j.val ≠ (pOpenK hc').val := fun e => hjk (Fin.ext e); omega
                    let kt : Fin (c'.1.1 + 2) := ⟨(pOpenK hc').val - 1, by have := (pOpenK hc').isLt; omega⟩
                    refine ⟨⟨(pOpenK hc').val - 1, by have := (pOpenK hc').isLt; omega⟩, ?_⟩
                    rw [← hval kt, Fin.succAbove_of_le_castSucc j kt
                      (Fin.le_def.mpr (show j.val ≤ kt.val by dsimp [kt]; omega))]
                    exact congrArg (pFillerFn hc')
                      (Fin.ext (show (pOpenK hc').val - 1 + 1 = (pOpenK hc').val by omega)) |>.trans hfk0
                obtain ⟨t₀, ht₀⟩ := hex0
                let ku : Fin (c'.1.1 + 2) := ⟨(pOpenK hc).val, by have := (pOpenK hc).isLt; omega⟩
                have hs1 : (pFillerFn hc' (j.succAbove ku)).1 = p1 := by rw [hval]; exact hk1
                have hs_ge : (pOpenK hc').val + 1 ≤ (j.succAbove ku).val := by
                  by_contra hlt; exact hfk_lt _ (by omega) hs1
                have ha_lt : (pOpenA hc').val < (pOpenA hc).val := by
                  rcases eq_or_lt_of_le hs_ge with heqs | hgts
                  · exfalso
                    have hseq : j.succAbove ku = (pOpenK hc').succ := Fin.ext heqs.symm
                    have haeq : pOpenA hc = pOpenA hc' := by
                      show (c.2 (pOpenK hc)).2 = pOpenA hc'
                      have := congrArg Prod.snd (hval ku); rw [hseq, hfk1] at this; exact this.symm
                    exact hopen t₀ (ht₀.trans (Prod.ext rfl haeq.symm))
                  · have hltf := pFillerFn_strict hc' (pOpenK hc').succ (j.succAbove ku)
                      (Fin.lt_def.mpr hgts)
                    have hfeq : pFillerFn hc' (j.succAbove ku) = (p1, pOpenA hc) := by
                      rw [hval]; exact Prod.ext hk1 rfl
                    rw [hfk1, hfeq] at hltf
                    have : (pOpenA hc').val ≤ (pOpenA hc).val := hltf.2.1
                    have : (pOpenA hc').val ≠ (pOpenA hc).val :=
                      fun e => hltf.2.2 (Prod.ext rfl (Fin.ext e))
                    omega
                simp only [pOpenRank, dif_pos hc, dif_pos hc', heq_m] at hrk_le
                have : (pOpenA hc).val < d + 1 := (pOpenA hc).isLt; omega
            · have hff' : prismFn (pFiller hc') = pFillerFn hc' := prismFn_mk _
              have hme : c.1.1 + 1 = c'.1.1 + 2 := by omega
              let αf : Fin (c'.1.1 + 3) → Fin (c'.1.1 + 3) :=
                fun t => α.toOrderHom ⟨t.val, show t.val < c.1.1 + 2 by
                  have : t.val < c'.1.1 + 3 := t.isLt; omega⟩
              have hαf_id : ∀ t, αf t = t :=
                kit.fin_id (fun a b hab => hsm (Fin.lt_def.mpr hab))
              have hval : ∀ t : Fin (c'.1.1 + 3),
                  pFillerFn hc' t =
                    c.2 ⟨t.val, show t.val < c.1.1 + 2 by
                      have : t.val < c'.1.1 + 3 := t.isLt; omega⟩ := fun t => by
                have h1 := congrFun (congrArg prismFn hα)
                  ⟨t.val, show t.val < c.1.1 + 2 by have : t.val < c'.1.1 + 3 := t.isLt; omega⟩
                have h2 : pFillerFn hc' (αf t) = c.2 ⟨t.val, _⟩ :=
                  (congrFun hff' (αf t)).symm.trans (h1.trans (congrFun hpf _))
                rw [hαf_id t] at h2; exact h2
              obtain ⟨_, _, hopen⟩ := pOpenK_spec hc
              obtain ⟨hk1', hk2', _⟩ := pOpenK_spec hc'
              let k'1 : Fin (c.1.1 + 2) :=
                ⟨(pOpenK hc').val + 1, by have := (pOpenK hc').isLt; omega⟩
              have hk'1_eq : (c.2 k'1).1 = ⟨p.val + 1, by omega⟩ := by
                have hv := hval (pOpenK hc').succ
                dsimp only [pFillerFn, Fin.val_succ] at hv
                rw [dif_neg (by omega), if_neg (by omega)] at hv
                exact (congrArg Prod.fst hv).symm.trans hk1'
              have hk'1_min : ∀ t : Fin (c.1.1 + 2), t < k'1 →
                  (c.2 t).1 ≠ ⟨p.val + 1, by omega⟩ := fun t ht => by
                have htv : t.val ≤ (pOpenK hc').val := by
                  have : t.val < k'1.val := ht; dsimp [k'1] at this; omega
                rw [← hval ⟨t.val, by have := (pOpenK hc').isLt; omega⟩]
                dsimp only [pFillerFn]
                by_cases h1 : t.val < (pOpenK hc').val
                · rw [dif_pos h1]
                  exact hk2' ⟨t.val, by have := (pOpenK hc').isLt; omega⟩ (Fin.lt_def.mpr h1)
                · rw [dif_neg h1, if_pos (by omega)]
                  intro e; have := congrArg Fin.val e; dsimp at this; omega
              have hkeq : k'1 = pOpenK hc := pOpenK_unique hc k'1 hk'1_eq hk'1_min
              have haeq : pOpenA hc = pOpenA hc' := by
                show (c.2 (pOpenK hc)).2 = pOpenA hc'
                rw [← hkeq]
                have hv := hval (pOpenK hc').succ
                dsimp only [pFillerFn, Fin.val_succ] at hv
                rw [dif_neg (by omega), if_neg (by omega)] at hv
                exact (congrArg Prod.snd hv).symm
              let k'0 : Fin (c.1.1 + 2) :=
                ⟨(pOpenK hc').val, by have := (pOpenK hc').isLt; omega⟩
              apply hopen k'0
              have hv0 := hval (pOpenK hc').castSucc
              dsimp only [pFillerFn, Fin.val_castSucc] at hv0
              rw [dif_neg (lt_irrefl _), if_pos rfl] at hv0
              exact hv0.symm.trans (Prod.ext rfl haeq.symm)
      -- Show all faces `j ≠ k` lie in `A`
      have hfaces : ∀ (j : Fin (c.1.1 + 3)), j ≠ k →
          X.δ j τ ∈ A.obj (Opposite.op ⦋c.1.1 + 1⦌) := fun j hj => by
        rcases pFiller_face_rank hp hqd hc j hj with hP | ⟨c', hc', hrk_lt, hmem'⟩
        · exact Or.inl hP
        · right; rw [Subfunctor.iSup_obj, Set.mem_iUnion]
          have hc'S : c' ∈ S := by
            by_contra hnot
            have : c' ∈ allOpen \ S := Finset.mem_sdiff.mpr ⟨(hmemAll c').mpr hc', hnot⟩
            exact not_le_of_gt hrk_lt (hc_min c' this)
          exact ⟨⟨c', hc'S, hc'⟩, hmem'⟩
      -- Fill the horn `Λ[c.1.1 + 2, k]` in `E`!
      let F : ∀ (j : Fin (c.1.1 + 3)), j ≠ k → E _⦋c.1.1 + 1⦌ :=
        fun j hj => fS.app (Opposite.op ⦋c.1.1 + 1⦌) ⟨X.δ j τ, hfaces j hj⟩
      have hcompat : ∀ (i j : Fin (c.1.1 + 2)), i ≤ j →
          ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
            E.δ i (F j.succ hj) = E.δ j (F i.castSucc hi) := fun i j hij hi hj => by
        dsimp only [F]
        have h1 := (NatTrans.naturality_apply fS (SimplexCategory.δ i).op
          ⟨X.δ j.succ τ, hfaces j.succ hj⟩).symm
        have h2 := (NatTrans.naturality_apply fS (SimplexCategory.δ j).op
          ⟨X.δ i.castSucc τ, hfaces i.castSucc hi⟩).symm
        refine h1.trans (Eq.trans ?_ h2.symm)
        congr 1; apply Subtype.ext
        change (X.map (SimplexCategory.δ j.succ).op ≫ X.map (SimplexCategory.δ i).op) τ =
          (X.map (SimplexCategory.δ i.castSucc).op ≫ X.map (SimplexCategory.δ j).op) τ
        rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, SimplexCategory.δ_comp_δ hij]
      have hw_ex : ∃ w : E _⦋c.1.1 + 2⦌, ∀ (j : Fin (c.1.1 + 3)) (hj : j ≠ k),
          E.δ j w = F j hj := by
        by_cases hk0 : k = 0
        · -- Special left horn! Show `p = 0`, `pOpenA hc = 0`, and edge01 is `prismEdge01 q d`!
          have hkv0 : (pOpenK hc).val = 0 := congrArg Fin.val hk0
          obtain ⟨hk1, _, _⟩ := pOpenK_spec hc
          have hkz : pOpenK hc = 0 := Fin.ext hkv0
          have hp0 : p = 0 := by
            by_contra hpn
            obtain ⟨t, ht⟩ := hc.2.1 0 (fun e => hpn e.symm)
            have hle : (c.2 0).1 ≤ (c.2 t).1 := (isChainStrict_mono hc.1 0 t (Fin.zero_le t)).1
            rw [← hkz, hk1, ht] at hle
            exact absurd (Fin.le_def.mp hle) (by simp)
          have ha0 : pOpenA hc = 0 := by
            obtain ⟨t, ht⟩ := hc.2.2.1 0
            have hle : (c.2 (pOpenK hc)).2 ≤ (c.2 t).2 :=
              (isChainStrict_mono hc.1 (pOpenK hc) t (hkz.symm ▸ Fin.zero_le t)).2
            rw [ht] at hle
            exact le_antisymm hle (Fin.zero_le _)
          have hedge_eq : X.map (edge01 c.1.1).op (X.δ (Fin.last (c.1.1 + 2)) τ) =
              prismEdge01 q d := by
            apply prismSimplex_ext; funext t
            have hL : prismFn (X.map (edge01 c.1.1).op (X.δ (Fin.last (c.1.1 + 2)) τ)) t =
                pFillerFn hc ((Fin.last (c.1.1 + 2)).succAbove ((edge01 c.1.1).toOrderHom t)) :=
              pFiller_δ hc (Fin.last (c.1.1 + 2)) ((edge01 c.1.1).toOrderHom t)
            have hR : prismFn (prismEdge01 q d) t =
                (⟨t.val, show t.val < q + 2 by have : t.val < 2 := t.isLt; omega⟩, 0) :=
              congrFun (prismFn_mk _) t
            rw [hL, hR]
            have hsub : (Fin.last (c.1.1 + 2)).succAbove ((edge01 c.1.1).toOrderHom t) =
                ⟨t.val, by have : t.val < 2 := t.isLt; omega⟩ := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
            rw [hsub]; dsimp only [pFillerFn]
            fin_cases t
            · change (if h : 0 < (pOpenK hc).val then _ else if 0 = (pOpenK hc).val then _ else _) = _
              rw [dif_neg (by omega), if_pos (by omega)]
              exact Prod.ext hp0 ha0
            · change (if h : 1 < (pOpenK hc).val then _ else if 1 = (pOpenK hc).val then _ else _) = _
              rw [dif_neg (by omega), if_neg (by omega)]
              have h0eq : (⟨0, by omega⟩ : Fin (c.1.1 + 2)) = pOpenK hc := Fin.ext hkv0.symm
              simp only [Nat.sub_self, h0eq]
              exact Prod.ext (hk1.trans (Fin.ext (show p.val + 1 = 1 by rw [hp0]; rfl))) ha0
          let F0 : ∀ (j : Fin (c.1.1 + 3)), j ≠ 0 → E _⦋c.1.1 + 1⦌ :=
            fun j hj => F j (hk0.symm ▸ hj)
          have hiso : IsQuasiIso
              (E.map (edge01 c.1.1).op (F0 (Fin.last (c.1.1 + 2)) (Fin.last_pos.ne'))) := by
            have hnat := (NatTrans.naturality_apply fS (edge01 c.1.1).op
              ⟨X.δ (Fin.last (c.1.1 + 2)) τ,
                hfaces _ (hk0.symm ▸ Fin.last_pos.ne')⟩).symm
            change IsQuasiIso (E.map (edge01 c.1.1).op (fS.app _ _))
            rw [hnat]
            have hmemP : prismEdge01 q d ∈ (prismSub q d p).obj (Opposite.op ⦋1⦌) :=
              hp0 ▸ prismEdge01_mem q d hqd
            have hsub_eq : (A : SSet.{0}).map (edge01 c.1.1).op
                ⟨X.δ (Fin.last (c.1.1 + 2)) τ, hfaces _ (hk0.symm ▸ Fin.last_pos.ne')⟩ =
                ⟨prismEdge01 q d, Or.inl hmemP⟩ := Subtype.ext hedge_eq
            rw [hsub_eq, hfS _ _ hmemP]
            exact hspecial hp0
          obtain ⟨w, hw⟩ := kit.left c.1.1 F0
            (fun i j hij hi hj => hcompat i j hij (hk0.symm ▸ hi) (hk0.symm ▸ hj)) hiso
          exact ⟨w, fun j hj => hw j (hk0 ▸ hj)⟩
        · exact kit.inner k (Nat.pos_of_ne_zero fun e => hk0 (Fin.ext e))
            (Fin.castSucc_lt_last (pOpenK hc)) F hcompat
      obtain ⟨w, hw⟩ := hw_ex
      obtain ⟨f₁, hf₁, _⟩ := kit.attach A k τ hτ_nd hσ_nd hσ_not hfaces fS w hw
      have hsub_eq : subOf (insert c S) = A ⊔ Subcomplex.ofSimplex τ := by
        ext n x
        change (x ∈ P₀.obj n ∨ _) ↔ (x ∈ P₀.obj n ∨ _) ∨ x ∈ (Subcomplex.ofSimplex τ).obj n
        simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
        constructor
        · rintro (hP | ⟨⟨y, hyS, hy⟩, hmy⟩)
          · exact Or.inl (Or.inl hP)
          · rcases Finset.mem_insert.mp hyS with rfl | hyS'
            · exact Or.inr hmy
            · exact Or.inl (Or.inr ⟨⟨y, hyS', hy⟩, hmy⟩)
        · rintro ((hP | ⟨⟨y, hyS, hy⟩, hmy⟩) | hmc)
          · exact Or.inl hP
          · exact Or.inr ⟨⟨y, Finset.mem_insert_of_mem hyS, hy⟩, hmy⟩
          · exact Or.inr ⟨⟨c, Finset.mem_insert_self c S, hc⟩, hmc⟩
      let castHom : (subOf (insert c S) : SSet.{0}) ⟶ ((A ⊔ Subcomplex.ofSimplex τ : X.Subcomplex) : SSet.{0}) :=
        { app := fun n => TypeCat.ofHom fun s => ⟨s.1, hsub_eq ▸ s.2⟩ }
      have hsub' : insert c S ⊆ allOpen := Finset.insert_subset_iff.mpr ⟨hc_all, hsub⟩
      have hsdiff : allOpen \ insert c S = (allOpen \ S).erase c := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hcard' : (allOpen \ insert c S).card = rem := by
        rw [hsdiff, Finset.card_erase_of_mem hc_sd, hcard]; rfl
      have hlow' : ∀ x ∈ insert c S, ∀ y ∈ allOpen, y ∉ insert c S →
          pOpenRank p hp x ≤ pOpenRank p hp y := by
        intro x hx y hy hyn
        have hy_sd : y ∈ allOpen \ S :=
          Finset.mem_sdiff.mpr ⟨hy, fun h => hyn (Finset.mem_insert_of_mem h)⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hc_min y hy_sd
        · exact hlow x hxS y hy (Finset.mem_sdiff.mp hy_sd).2
      exact ih (insert c S) hsub' hcard' hlow' (castHom ≫ f₁)
        (fun n x hx => (hf₁ n x (Or.inl hx)).trans (hfS n x hx))
  have hempty_P : ∀ {n : SimplexCategoryᵒᵖ} {x : X.obj n},
      x ∈ (subOf ∅).obj n → x ∈ P₀.obj n := by
    rintro n x (hP | hU)
    · exact hP
    · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU
      obtain ⟨⟨_, hS, _⟩, _⟩ := hU; exact absurd hS (Finset.notMem_empty _)
  obtain ⟨fAll, hfAll⟩ := hstep allOpen.card ∅ (Finset.empty_subset _)
    (by simp) (fun _ h => absurd h (Finset.notMem_empty _))
    ({ app := fun n => TypeCat.ofHom fun s => f₀.app n ⟨s.1, hempty_P s.2⟩
       naturality := fun {_ _} β => congrArg TypeCat.ofHom (funext fun s =>
         NatTrans.naturality_apply f₀ β ⟨s.1, hempty_P s.2⟩) })
    (fun _ _ _ => rfl)
  have htop : ∀ (n : SimplexCategoryᵒᵖ) (s : X.obj n), s ∈ (subOf allOpen).obj n := by
    intro n s
    induction n using Opposite.rec with | op m =>
    change s ∈ (subOf allOpen).obj (Opposite.op ⦋m.len⦌)
    by_cases hP : s ∈ P₀.obj (Opposite.op ⦋m.len⦌)
    · exact Or.inl hP
    · obtain ⟨r, α, g, hg, hfac⟩ := factor_prism_strict m.len s
      let u := mkPrismSimplex g (isChainStrict_mono hg)
      have hu_not : u ∉ P₀.obj (Opposite.op ⦋r⦌) := fun hu => hP (hfac ▸ P₀.map α.op hu)
      obtain ⟨hh1, hh2⟩ := (not_mem_prismSub_iff u).mp hu_not
      have huf : prismFn u = g := prismFn_mk _
      rw [huf] at hh1 hh2
      rw [← hfac]; apply (subOf allOpen).map α.op
      right; rw [Subfunctor.iSup_obj, Set.mem_iUnion]
      rcases prism_classify hp hqd g hg hh1 hh2 with
        ⟨c, hc, hr, hfn⟩ | ⟨c, hc, hr, hfn⟩
      · refine ⟨⟨c, (hmemAll c).mpr hc, hc⟩, ?_⟩
        let iso : ⦋r⦌ ⟶ ⦋c.1.1 + 1⦌ :=
          SimplexCategory.Hom.mk ⟨fun t => ⟨t.val, show t.val < c.1.1 + 2 by
            have : t.val < r + 1 := t.isLt; omega⟩, fun _ _ h => h⟩
        have hueq : X.map iso.op (pSimplex hc) = u := by
          apply prismSimplex_ext; funext t
          exact (congrFun (@prismFn_mk q d (c.1.1 + 1) c.2 (isChainStrict_mono hc.1))
              (iso.toOrderHom t)).trans
            ((hfn ⟨t.val, by have : t.val < r + 1 := t.isLt; omega⟩).trans (congrFun huf t).symm)
        change u ∈ _
        rw [← hueq, ← pFiller_δ_k hc]
        exact (Subcomplex.ofSimplex (pFiller hc)).map iso.op
          ((Subcomplex.ofSimplex (pFiller hc)).map (SimplexCategory.δ _).op
            (Subcomplex.mem_ofSimplex_obj _))
      · refine ⟨⟨c, (hmemAll c).mpr hc, hc⟩, ?_⟩
        let iso : ⦋r⦌ ⟶ ⦋c.1.1 + 2⦌ :=
          SimplexCategory.Hom.mk ⟨fun t => ⟨t.val, show t.val < c.1.1 + 3 by
            have : t.val < r + 1 := t.isLt; omega⟩, fun _ _ h => h⟩
        have hueq : X.map iso.op (pFiller hc) = u := by
          apply prismSimplex_ext; funext t
          exact (congrFun (@prismFn_mk q d (c.1.1 + 2) (pFillerFn hc)
              (isChainStrict_mono (pFillerFn_strict hc))) (iso.toOrderHom t)).trans
            ((hfn ⟨t.val, by have : t.val < r + 1 := t.isLt; omega⟩).trans (congrFun huf t).symm)
        change u ∈ _
        rw [← hueq]
        exact (Subcomplex.ofSimplex (pFiller hc)).map iso.op (Subcomplex.mem_ofSimplex_obj _)
  let toAll : X ⟶ (subOf allOpen : SSet.{0}) :=
    { app := fun n => TypeCat.ofHom fun s => ⟨s, htop n s⟩ }
  refine ⟨toAll ≫ fAll, ?_⟩
  apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
  exact hfAll n s.1 s.2

end M3B

namespace M4A
open M12 M3 M3B
structure BoxKit : Prop where
  prism : ∀ {E : SSet.{0}} [Quasicategory E] (q d : ℕ) (p : Fin (q + 2))
    (_ : p.val < q + 1) (_ : q ≠ 0 ∨ d ≠ 0)
    (hmem01 : p = 0 → prismEdge01 q d ∈ (prismSub q d p).obj (Opposite.op ⦋1⦌))
    (f₀ : (prismSub q d p : SSet.{0}) ⟶ E),
    (∀ (hp0 : p = 0),
      IsQuasiIso (f₀.app (Opposite.op ⦋1⦌) ⟨prismEdge01 q d, hmem01 hp0⟩)) →
    ∃ f : (Δ[q + 1] ⊗ Δ[d] : SSet.{0}) ⟶ E, (prismSub q d p).ι ≫ f = f₀
  prism01_mem : ∀ (q d : ℕ), q ≠ 0 ∨ d ≠ 0 →
    prismEdge01 q d ∈ (prismSub q d 0).obj (Opposite.op ⦋1⦌)
  classify_horn : ∀ {m : ℕ} (k : Fin (m + 2)) {n : SimplexCategory} (α : n ⟶ ⦋m + 1⦌),
    (∃ (j : Fin (m + 2)) (α' : n ⟶ ⦋m⦌), j ≠ k ∧ α' ≫ SimplexCategory.δ j = α) ∨
    Function.Surjective α.toOrderHom ∨
    (∃ α₀ : n ⟶ ⦋m⦌, Function.Surjective α₀.toOrderHom ∧ α = α₀ ≫ SimplexCategory.δ k)
  surj_sec : ∀ {n : SimplexCategory} {r : ℕ} (α : n ⟶ ⦋r⦌),
    Function.Surjective α.toOrderHom → ∃ ι : ⦋r⦌ ⟶ n, ι ≫ α = 𝟙 ⦋r⦌
  ez_dim : ∀ {X : SSet.{0}} {r₁ r₂ : ℕ} {y₁ : X _⦋r₁⦌} {y₂ : X _⦋r₂⦌},
    IsNonDeg y₁ → IsNonDeg y₂ → ∀ {n : SimplexCategory} {α₁ : n ⟶ ⦋r₁⦌} {α₂ : n ⟶ ⦋r₂⦌},
    Function.Surjective α₁.toOrderHom → Function.Surjective α₂.toOrderHom →
    X.map α₁.op y₁ = X.map α₂.op y₂ → r₁ = r₂
  ez_map : ∀ {X : SSet.{0}} {r : ℕ} {y₁ y₂ : X _⦋r⦌},
    IsNonDeg y₁ → ∀ {n : SimplexCategory} {α₁ α₂ : n ⟶ ⦋r⦌},
    Function.Surjective α₁.toOrderHom → X.map α₁.op y₁ = X.map α₂.op y₂ → α₁ = α₂
  mem_bdry : ∀ {d : ℕ} {n : SimplexCategory} (α : n ⟶ ⦋d⦌),
    stdSimplex.objEquiv.{0}.symm α ∈ (boundary.{0} d).obj (Opposite.op n) ↔
      ¬ Function.Surjective α.toOrderHom

/-! ### 1. Box horn-pair subcomplex attachment `(A × Δ[d] ⊔ X × ∂Δ[d]) ↪ ((A ⊔ τ) × Δ[d] ⊔ X × ∂Δ[d])` -/

def boxSub {X : SSet.{0}} (A : X.Subcomplex) (d : ℕ) : (X ⊗ Δ[d] : SSet.{0}).Subcomplex where
  obj n := { s | s.1 ∈ A.obj n ∨ s.2 ∈ (∂Δ[d]).obj n }
  map α _ hs := hs.imp (fun h => A.map α h) (fun h => (∂Δ[d]).map α h)

lemma mem_horn_of_ne {q : ℕ} (p j : Fin (q + 2)) (hj : j ≠ p) {n : SimplexCategory}
    (α' : n ⟶ ⦋q⦌) :
    stdSimplex.objEquiv.symm (α' ≫ SimplexCategory.δ j) ∈ (Λ[q + 1, p]).obj (Opposite.op n) := by
  rw [horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [stdSimplex.mem_face_iff]
  exact fun t => Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr (Fin.succAbove_ne j _))

lemma mem_horn_elim {q : ℕ} (p : Fin (q + 2)) {n : SimplexCategory} (α : n ⟶ ⦋q + 1⦌)
    (h : stdSimplex.objEquiv.symm α ∈ (Λ[q + 1, p]).obj (Opposite.op n)) :
    ∃ j : Fin (q + 2), j ≠ p ∧ ∀ t, α.toOrderHom t ≠ j := by
  rw [horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at h
  obtain ⟨⟨j, hj⟩, hmem⟩ := h
  rw [stdSimplex.mem_face_iff] at hmem
  exact ⟨j, hj, fun t => Finset.mem_singleton.not.mp (Finset.mem_compl.mp (hmem t))⟩

lemma box_horn_attach (bk : BoxKit) {X E : SSet.{0}} [Quasicategory E]
    (A : X.Subcomplex) (d q : ℕ) (p : Fin (q + 2)) (hp : p.val < q + 1)
    (hqd : q ≠ 0 ∨ d ≠ 0) (τ : X _⦋q + 1⦌)
    (hτ : IsNonDeg τ) (hσ : IsNonDeg (X.δ p τ))
    (hσ_not : X.δ p τ ∉ A.obj (Opposite.op ⦋q⦌))
    (hfaces : ∀ (j : Fin (q + 2)), j ≠ p → X.δ j τ ∈ A.obj (Opposite.op ⦋q⦌))
    (f₀ : (boxSub A d : SSet.{0}) ⟶ E)
    (hspecial : p = 0 →
      ∃ hmem : ((X.map (edge01 q).op τ,
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)) :
          (X ⊗ Δ[d] : SSet.{0}) _⦋1⦌) ∈ (boxSub A d).obj (Opposite.op ⦋1⦌),
        IsQuasiIso (f₀.app (Opposite.op ⦋1⦌) ⟨_, hmem⟩)) :
    ∃ f₁ : (boxSub (A ⊔ Subcomplex.ofSimplex τ) d : SSet.{0}) ⟶ E,
      ∀ (n : SimplexCategoryᵒᵖ) (s : (X ⊗ Δ[d] : SSet.{0}).obj n)
        (hs : s ∈ (boxSub A d).obj n),
        f₁.app n ⟨s, hs.imp Or.inl id⟩ = f₀.app n ⟨s, hs⟩ := by
  have hmap_mem : ∀ {n : SimplexCategoryᵒᵖ} (s : (prismSub q d p : SSet.{0}).obj n),
      ((X.map (stdSimplex.objEquiv s.1.1).op τ, s.1.2) : (X ⊗ Δ[d] : SSet.{0}).obj n) ∈
        (boxSub A d).obj n := by
    intro n s
    rcases s.2 with hH | hB
    · left
      have hH' : stdSimplex.objEquiv.symm (stdSimplex.objEquiv s.1.1) ∈
          (Λ[q + 1, p]).obj (Opposite.op n.unop) := by
        rw [Equiv.symm_apply_apply]; exact hH
      obtain ⟨j, hj, hne⟩ := mem_horn_elim p _ hH'
      rcases bk.classify_horn p (stdSimplex.objEquiv s.1.1) with
        ⟨j', α', hj', hfac⟩ | hsurj | ⟨α₀, hsurj₀, hfac⟩
      · rw [← hfac, op_comp, Functor.map_comp_apply]; exact A.map α'.op (hfaces j' hj')
      · obtain ⟨t, ht⟩ := hsurj j; exact absurd ht (hne t)
      · have : j = p := by
          by_contra hjp
          have : ∃ i, p.succAbove i = j := by
            by_cases hlt : j.val < p.val
            · exact ⟨⟨j.val, by have := p.isLt; omega⟩,
                Fin.succAbove_of_castSucc_lt p _ (Fin.lt_def.mpr hlt)⟩
            · exact ⟨⟨j.val - 1, by have := j.isLt; omega⟩,
                (Fin.succAbove_of_le_castSucc p _ (Fin.le_def.mpr (by
                  have : j.val ≠ p.val := fun e => hjp (Fin.ext e); dsimp; omega))).trans
                  (Fin.ext (by
                    have : j.val ≠ p.val := fun e => hjp (Fin.ext e); dsimp; omega))⟩
          obtain ⟨i, hi⟩ := this
          obtain ⟨t, ht⟩ := hsurj₀ i
          apply hne t
          rw [hfac]; change p.succAbove (α₀.toOrderHom t) = j; rw [ht, hi]
        exact absurd this hj
    · exact Or.inr hB
  let g₀ : (prismSub q d p : SSet.{0}) ⟶ E :=
    { app := fun n => TypeCat.ofHom fun s =>
        f₀.app n ⟨(X.map (stdSimplex.objEquiv s.1.1).op τ, s.1.2), hmap_mem s⟩
      naturality := fun {n₁ n₂} β => by
        apply congrArg TypeCat.ofHom; funext s
        refine Eq.trans ?_ (NatTrans.naturality_apply f₀ β
          ⟨(X.map (stdSimplex.objEquiv s.1.1).op τ, s.1.2), hmap_mem s⟩)
        exact congrArg (f₀.app n₂) (Subtype.ext
          (Prod.ext (Functor.map_comp_apply X (stdSimplex.objEquiv s.1.1).op β τ) rfl)) }
  obtain ⟨w, hw⟩ := bk.prism q d p hp hqd (fun hp0 => hp0 ▸ bk.prism01_mem q d hqd) g₀ (fun hp0 => by
    subst hp0
    obtain ⟨hmem, hiso⟩ := hspecial rfl
    have heq : g₀.app (Opposite.op ⦋1⦌) ⟨prismEdge01 q d, bk.prism01_mem q d hqd⟩ =
        f₀.app (Opposite.op ⦋1⦌)
          ⟨(X.map (edge01 q).op τ,
            stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)), hmem⟩ :=
      congrArg (f₀.app (Opposite.op ⦋1⦌)) (Subtype.ext (Prod.ext
        (congrArg (fun k : ⦋1⦌ ⟶ ⦋q + 1⦌ => X.map k.op τ)
          (Equiv.apply_symm_apply stdSimplex.objEquiv.{0} (edge01 q))) rfl))
    exact heq.symm ▸ hiso)
  have hagree_A : ∀ {n : SimplexCategoryᵒᵖ} (α : n.unop ⟶ ⦋q + 1⦌) (y : (Δ[d]).obj n)
      (hA : X.map α.op τ ∈ A.obj n ∨ y ∈ (∂Δ[d]).obj n),
      f₀.app n ⟨(X.map α.op τ, y), hA⟩ = w.app n (stdSimplex.objEquiv.symm α, y) := by
    intro n α y hA
    have hP : (stdSimplex.objEquiv.symm α, y) ∈ (prismSub q d p).obj n := by
      rcases hA with hAx | hBy
      · left
        rcases bk.classify_horn p α with ⟨j, α', hj, hfac⟩ | hsurj | ⟨α₀, hsurj₀, hfac⟩
        · rw [← hfac]; exact mem_horn_of_ne p j hj α'
        · obtain ⟨ι, hι⟩ := bk.surj_sec α hsurj
          have h1 : X.map ι.op (X.map α.op τ) ∈ A.obj (Opposite.op ⦋q + 1⦌) := A.map ι.op hAx
          rw [← Functor.map_comp_apply, ← op_comp, hι, op_id, X.map_id] at h1
          exact absurd (A.map (SimplexCategory.δ p).op h1) hσ_not
        · obtain ⟨ι₀, hι₀⟩ := bk.surj_sec α₀ hsurj₀
          have h1 : X.map ι₀.op (X.map α.op τ) ∈ A.obj (Opposite.op ⦋q⦌) := A.map ι₀.op hAx
          rw [hfac, op_comp, Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
            hι₀, op_id, X.map_id] at h1
          exact absurd h1 hσ_not
      · exact Or.inr hBy
    have h1 := (congrArg (fun k => k.app n ⟨(stdSimplex.objEquiv.symm α, y), hP⟩) hw).symm
    refine Eq.trans ?_ h1
    change f₀.app n ⟨(X.map α.op τ, y), hA⟩ =
      f₀.app n ⟨(X.map (stdSimplex.objEquiv (stdSimplex.objEquiv.symm α)).op τ, y), _⟩
    rfl
  have hagree_off : ∀ {n : SimplexCategoryᵒᵖ} (α₁ α₂ : n.unop ⟶ ⦋q + 1⦌),
      X.map α₁.op τ = X.map α₂.op τ → X.map α₁.op τ ∉ A.obj n → α₁ = α₂ := by
    intro n α₁ α₂ heq hna
    have hnm : ∀ α : n.unop ⟶ ⦋q + 1⦌, X.map α.op τ ∉ A.obj n →
        ¬ ∃ (j : Fin (q + 2)) (α' : n.unop ⟶ ⦋q⦌), j ≠ p ∧ α' ≫ SimplexCategory.δ j = α := by
      rintro α h ⟨j, α', hj, rfl⟩; exact h (by rw [op_comp, Functor.map_comp_apply]; exact A.map _ (hfaces j hj))
    rcases bk.classify_horn p α₁ with hm1 | hs1 | ⟨α₀₁, hs01, hf1⟩
    · exact absurd hm1 (hnm α₁ hna)
    · rcases bk.classify_horn p α₂ with hm2 | hs2 | ⟨α₀₂, hs02, hf2⟩
      · exact absurd hm2 (hnm α₂ (heq ▸ hna))
      · exact bk.ez_map hτ hs1 heq
      · exfalso
        have : X.map α₁.op τ = X.map α₀₂.op (X.δ p τ) := by
          rw [heq, hf2, op_comp, Functor.map_comp_apply]; rfl
        have := bk.ez_dim hτ hσ hs1 hs02 this; omega
    · rcases bk.classify_horn p α₂ with hm2 | hs2 | ⟨α₀₂, hs02, hf2⟩
      · exact absurd hm2 (hnm α₂ (heq ▸ hna))
      · exfalso
        have : X.map α₀₁.op (X.δ p τ) = X.map α₂.op τ := by
          rw [← heq, hf1, op_comp, Functor.map_comp_apply]; rfl
        have := bk.ez_dim hσ hτ hs01 hs2 this; omega
      · have : X.map α₀₁.op (X.δ p τ) = X.map α₀₂.op (X.δ p τ) := by
          change X.map α₀₁.op (X.map (SimplexCategory.δ p).op τ) =
            X.map α₀₂.op (X.map (SimplexCategory.δ p).op τ)
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
            ← hf1, ← hf2, heq]
        rw [hf1, hf2, bk.ez_map hσ hs01 this]
  let B := boxSub (A ⊔ Subcomplex.ofSimplex τ) d
  have hex : ∀ {n : SimplexCategoryᵒᵖ} (s : (B : SSet.{0}).obj n),
      s.1 ∉ (boxSub A d).obj n → ∃ α : n.unop ⟶ ⦋q + 1⦌, X.map α.op τ = s.1.1 := by
    intro n s hns
    rcases s.2 with (hA | hS) | hBd
    · exact absurd (Or.inl hA) hns
    · exact (Subcomplex.mem_ofSimplex_obj_iff τ s.1.1).mp hS
    · exact absurd (Or.inr hBd) hns
  let appFn : ∀ n, (B : SSet.{0}).obj n → E.obj n := fun n s =>
    if hs : s.1 ∈ (boxSub A d).obj n then f₀.app n ⟨s.1, hs⟩
    else w.app n (stdSimplex.objEquiv.symm (Classical.choose (hex s hs)), s.1.2)
  have happ_τ : ∀ {n : SimplexCategoryᵒᵖ} (α : n.unop ⟶ ⦋q + 1⦌) (y : (Δ[d]).obj n) (hB),
      appFn n ⟨(X.map α.op τ, y), hB⟩ = w.app n (stdSimplex.objEquiv.symm α, y) := by
    intro n α y hB
    dsimp only [appFn]; split_ifs with hs
    · exact hagree_A α y hs
    · have hspec : X.map (Classical.choose (hex ⟨(X.map α.op τ, y), hB⟩ hs)).op τ =
          X.map α.op τ := Classical.choose_spec (hex ⟨(X.map α.op τ, y), y |> fun _ => hB⟩ hs)
      have hna : X.map (Classical.choose (hex ⟨(X.map α.op τ, y), hB⟩ hs)).op τ ∉ A.obj n :=
        fun h => hs (Or.inl (hspec ▸ h))
      rw [hagree_off _ α hspec hna]
  refine ⟨{ app := fun n => TypeCat.ofHom (appFn n), naturality := ?_ }, ?_⟩
  · intro n₁ n₂ β
    apply congrArg TypeCat.ofHom; funext s
    change appFn n₂ ⟨(X ⊗ Δ[d]).map β s.1, B.map β s.2⟩ = E.map β (appFn n₁ s)
    by_cases hs : s.1 ∈ (boxSub A d).obj n₁
    · have hs₂ : (X ⊗ Δ[d]).map β s.1 ∈ (boxSub A d).obj n₂ := (boxSub A d).map β hs
      dsimp only [appFn]; rw [dif_pos hs₂, dif_pos hs]
      exact NatTrans.naturality_apply f₀ β ⟨s.1, hs⟩
    · obtain ⟨α, hα⟩ := hex s hs
      have hmem1 : ((X.map α.op τ, s.1.2) : (X ⊗ Δ[d]).obj n₁) ∈ B.obj n₁ :=
        Or.inl (Or.inr ((Subcomplex.mem_ofSimplex_obj_iff τ _).mpr ⟨α, rfl⟩))
      have he1 : s = ⟨(X.map α.op τ, s.1.2), hmem1⟩ := Subtype.ext (Prod.ext hα.symm rfl)
      have hmem2 : ((X.map (β.unop ≫ α).op τ, (Δ[d]).map β s.1.2) : (X ⊗ Δ[d]).obj n₂) ∈
          B.obj n₂ :=
        Or.inl (Or.inr ((Subcomplex.mem_ofSimplex_obj_iff τ _).mpr ⟨β.unop ≫ α, rfl⟩))
      have he2 : (⟨(X ⊗ Δ[d]).map β s.1, B.map β s.2⟩ : (B : SSet.{0}).obj n₂) =
          ⟨(X.map (β.unop ≫ α).op τ, (Δ[d]).map β s.1.2), hmem2⟩ :=
        Subtype.ext (Prod.ext (by
          change X.map β s.1.1 = X.map (β.unop ≫ α).op τ
          rw [← hα, op_comp, Functor.map_comp_apply]; rfl) rfl)
      exact ((congrArg (appFn n₂) he2).trans (happ_τ (β.unop ≫ α) _ _)).trans
        ((NatTrans.naturality_apply w β
          ((stdSimplex.objEquiv.symm α, s.1.2) : (Δ[q + 1] ⊗ Δ[d]).obj n₁)).trans
          (congrArg (E.map β) ((congrArg (appFn n₁) he1).trans (happ_τ α _ _)).symm))
  · intro n s hs
    change appFn n ⟨s, _⟩ = f₀.app n ⟨s, hs⟩
    dsimp only [appFn]; rw [dif_pos hs]

/-! ### 2. Extending homotopies `A ⊗ Δ[1] ⟶ E` to `A ⊗ nerve WalkingIso ⟶ E` -/

def altSimplex (b : Bool) (r : ℕ) : (nerve WalkingIso) _⦋r⦌ where
  obj i := if b then !(i.val % 2 == 1) else (i.val % 2 == 1)
  map _ := PUnit.unit

lemma walkIso_ext {r : ℕ} {c₁ c₂ : (nerve WalkingIso) _⦋r⦌}
    (h : ∀ i : Fin (r + 1), c₁.obj i = c₂.obj i) : c₁ = c₂ :=
  CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun _ =>
      { hom := PUnit.unit, inv := PUnit.unit }) (fun _ => rfl))
    h (fun _ => rfl)

lemma altSimplex_obj (b : Bool) (r : ℕ) (i : Fin (r + 1)) :
    (altSimplex b r).obj i = (if b then !(i.val % 2 == 1) else (i.val % 2 == 1)) := rfl

lemma isNonDeg_nerve_of_adj {C : Type} [SmallCategory C] {r : ℕ} (c : (nerve C) _⦋r⦌)
    (hadj : ∀ i : Fin r, c.obj i.castSucc ≠ c.obj i.succ) : IsNonDeg c := by
  intro q hq β z heq
  have hsm : StrictMono β.toOrderHom := by
    intro a b hab
    apply lt_of_le_of_ne (β.toOrderHom.monotone (le_of_lt hab))
    intro he
    cases r with
    | zero => have : a.val < 1 := a.isLt; have : b.val < 1 := b.isLt; have : a.val < b.val := hab; omega
    | succ s =>
      let i : Fin (s + 1) := ⟨a.val, by have : b.val < s + 2 := b.isLt; have : a.val < b.val := hab; omega⟩
      have hbi : β.toOrderHom i.castSucc = β.toOrderHom i.succ :=
        le_antisymm (β.toOrderHom.monotone (Fin.castSucc_le_succ i))
          (le_trans (β.toOrderHom.monotone (Fin.le_def.mpr (show a.val + 1 ≤ b.val from hab)))
            (le_of_eq he.symm))
      apply hadj i
      rw [← heq]
      change z.obj (β.toOrderHom i.castSucc) = z.obj (β.toOrderHom i.succ)
      rw [hbi]
  have := Fintype.card_le_of_injective β.toOrderHom hsm.injective
  simp only [Fintype.card_fin] at this; omega

lemma isNonDeg_alt (b : Bool) (r : ℕ) : IsNonDeg (altSimplex b r) :=
  isNonDeg_nerve_of_adj _ fun i => by
    simp only [altSimplex_obj, Fin.val_castSucc, Fin.val_succ]
    have : (i.val % 2 == 1) ≠ ((i.val + 1) % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one i.val with h | h
      · have h2 : (i.val + 1) % 2 = 1 := by omega
        rw [h, h2]; simp
      · have h2 : (i.val + 1) % 2 = 0 := by omega
        rw [h, h2]; simp
    cases b <;> simpa using this

/-- Count the number of alternations of a simplex `c` of `nerve WalkingIso` (encoded via
the smallest `q ≥ 1` such that `c` factors monotonically through `altSimplex false q`). -/
def walkSub (q : ℕ) : (nerve WalkingIso).Subcomplex :=
  Subcomplex.ofSimplex (altSimplex false (q + 1))

lemma walkSub_mono (q : ℕ) : walkSub q ≤ walkSub (q + 1) := by
  rw [walkSub, Subcomplex.ofSimplex_le_iff]
  have heq : (nerve WalkingIso).δ (Fin.last (q + 2)) (altSimplex false (q + 2)) =
      altSimplex false (q + 1) :=
    walkIso_ext fun i => by
      change (((Fin.last (q + 2)).succAbove i).val % 2 == 1) = (i.val % 2 == 1)
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last i)]; rfl
  rw [← heq]
  exact (walkSub (q + 1)).map (SimplexCategory.δ _).op (Subcomplex.mem_ofSimplex_obj _)

lemma walkSub_sup_eq (q : ℕ) :
    walkSub q ⊔ Subcomplex.ofSimplex (altSimplex false (q + 2)) = walkSub (q + 1) :=
  sup_eq_right.mpr (walkSub_mono q)

lemma alt_δ0 (q : ℕ) :
    (nerve WalkingIso).δ 0 (altSimplex false (q + 2)) = altSimplex true (q + 1) :=
  walkIso_ext fun i => by
    change ((i.val + 1) % 2 == 1) = !(i.val % 2 == 1)
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · have h2 : (i.val + 1) % 2 = 1 := by omega
      rw [h, h2]; rfl
    · have h2 : (i.val + 1) % 2 = 0 := by omega
      rw [h, h2]; rfl

lemma alt_true_not_mem_walkSub (q : ℕ) :
    altSimplex true (q + 1) ∉ (walkSub q).obj (Opposite.op ⦋q + 1⦌) := by
  rw [walkSub, Subcomplex.mem_ofSimplex_obj_iff]
  rintro ⟨α, hα⟩
  have hobj : ∀ i : Fin (q + 2),
      ((α.toOrderHom i).val % 2 == 1) = !(i.val % 2 == 1) := fun i =>
    congrArg (fun c => c.obj i) hα
  have hstep : ∀ (k : ℕ) (hk : k < q + 2), k + 1 ≤ (α.toOrderHom ⟨k, hk⟩).val := by
    intro k; induction k with
    | zero =>
      intro hk
      have h0 := hobj ⟨0, hk⟩
      by_contra hz
      have : (α.toOrderHom ⟨0, hk⟩).val = 0 := by omega
      rw [this] at h0; exact Bool.false_ne_true h0
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.lt_of_succ_lt hk)
      have hle : (α.toOrderHom ⟨k, Nat.lt_of_succ_lt hk⟩).val ≤
          (α.toOrderHom ⟨k + 1, hk⟩).val :=
        α.toOrderHom.monotone (Fin.le_def.mpr (Nat.le_succ k))
      have hne : (α.toOrderHom ⟨k, Nat.lt_of_succ_lt hk⟩).val ≠
          (α.toOrderHom ⟨k + 1, hk⟩).val := by
        intro he
        have ha := hobj ⟨k, Nat.lt_of_succ_lt hk⟩
        have hb := hobj ⟨k + 1, hk⟩
        rw [← he, ha] at hb
        rcases Nat.mod_two_eq_zero_or_one k with hm | hm
        · have hm2 : (k + 1) % 2 = 1 := by omega
          rw [hm, hm2] at hb; exact Bool.false_ne_true hb.symm
        · have hm2 : (k + 1) % 2 = 0 := by omega
          rw [hm, hm2] at hb; exact Bool.false_ne_true hb
      omega
  have hlast := hstep (q + 1) (Nat.lt_succ_self (q + 1))
  have hlt : (α.toOrderHom ⟨q + 1, Nat.lt_succ_self (q + 1)⟩).val < q + 2 :=
    (α.toOrderHom _).isLt
  omega

lemma alt_faces_mem_walkSub (q : ℕ) (j : Fin (q + 3)) (hj : j ≠ 0) :
    (nerve WalkingIso).δ j (altSimplex false (q + 2)) ∈ (walkSub q).obj (Opposite.op ⦋q + 1⦌) := by
  rw [walkSub, Subcomplex.mem_ofSimplex_obj_iff]
  have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero fun e => hj (Fin.ext e)
  by_cases hjl : j = Fin.last (q + 2)
  · refine ⟨𝟙 ⦋q + 1⦌, ?_⟩
    rw [hjl]; apply walkIso_ext; intro i
    change (i.val % 2 == 1) = (((Fin.last (q + 2)).succAbove i).val % 2 == 1)
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last i)]; rfl
  · have hjlt : j.val < q + 2 := by
      have : j.val < q + 3 := j.isLt; have : j.val ≠ q + 2 := fun e => hjl (Fin.ext e); omega
    let fn : Fin (q + 2) → Fin (q + 2) := fun i =>
      if i.val < j.val then i
      else ⟨i.val - 1, show i.val - 1 < q + 2 by have : i.val < q + 2 := i.isLt; omega⟩
    let α : ⦋q + 1⦌ ⟶ ⦋q + 1⦌ := SimplexCategory.Hom.mk
      { toFun := fn
        monotone' := fun a b hab => by
          have : a.val ≤ b.val := hab
          apply Fin.le_def.mpr; dsimp only [fn]
          by_cases ha : a.val < j.val
          · rw [if_pos ha]; by_cases hb : b.val < j.val
            · rw [if_pos hb]; omega
            · rw [if_neg hb]; dsimp; omega
          · rw [if_neg ha]; have hb : ¬ b.val < j.val := by omega
            rw [if_neg hb]; dsimp; omega }
    refine ⟨α, walkIso_ext fun i => ?_⟩
    change ((fn i).val % 2 == 1) = ((j.succAbove i).val % 2 == 1)
    dsimp only [fn]
    by_cases hi : i.val < j.val
    · rw [if_pos hi, Fin.succAbove_of_castSucc_lt j i (Fin.lt_def.mpr hi)]; rfl
    · rw [if_neg hi, Fin.succAbove_of_le_castSucc j i (Fin.le_def.mpr (Nat.le_of_not_lt hi))]
      change ((i.val - 1) % 2 == 1) = ((i.val + 1) % 2 == 1)
      have : (i.val - 1) % 2 = (i.val + 1) % 2 := by omega
      rw [this]

lemma walkSub_exhaust {n : SimplexCategoryᵒᵖ} (c : (nerve WalkingIso).obj n) :
    ∃ q : ℕ, c ∈ (walkSub q).obj n := by
  refine ⟨2 * n.unop.len + 1, ?_⟩
  rw [walkSub, Subcomplex.mem_ofSimplex_obj_iff]
  let g : Fin (n.unop.len + 1) → Fin (2 * n.unop.len + 3) := fun i =>
    ⟨2 * i.val + if c.obj i then 1 else 0, by have := i.isLt; split_ifs <;> omega⟩
  refine ⟨SimplexCategory.Hom.mk
    { toFun := g
      monotone' := fun a b hab => by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_refl _
        · have : a.val + 1 ≤ b.val := hlt
          rw [Fin.le_def]; dsimp only [g]; split_ifs <;> omega }, ?_⟩
  apply walkIso_ext; intro i
  change ((2 * i.val + if c.obj i then 1 else 0) % 2 == 1) = c.obj i
  cases h : c.obj i <;> simp

lemma walk_box_extend (bk : BoxKit) {E : SSet.{0}} [Quasicategory E] (d : ℕ)
    (f₀ : (boxSub (walkSub 0) d : SSet.{0}) ⟶ E)
    (hiso : IsQuasiIso (f₀.app (Opposite.op ⦋1⦌)
      ⟨(altSimplex false 1, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)),
        Or.inl (Subcomplex.mem_ofSimplex_obj _)⟩)) :
    ∃ f : (nerve WalkingIso ⊗ Δ[d] : SSet.{0}) ⟶ E,
      (boxSub (walkSub 0) d).ι ≫ f = f₀ := by
  have hle : ∀ {a b : ℕ}, a ≤ b → walkSub a ≤ walkSub b := by
    intro a b hab; induction hab with
    | refl => exact le_refl _
    | @step b _ ih => exact le_trans ih (walkSub_mono b)
  have step : ∀ (q : ℕ) (fq : (boxSub (walkSub q) d : SSet.{0}) ⟶ E),
      (∀ (n : SimplexCategoryᵒᵖ) (s) (hs : s ∈ (boxSub (walkSub 0) d).obj n),
        fq.app n ⟨s, hs.imp (fun h => hle (Nat.zero_le q) n h) id⟩ = f₀.app n ⟨s, hs⟩) →
      { fq' : (boxSub (walkSub (q + 1)) d : SSet.{0}) ⟶ E //
        ∀ (n : SimplexCategoryᵒᵖ) (s) (hs : s ∈ (boxSub (walkSub q) d).obj n),
          fq'.app n ⟨s, hs.imp (fun h => walkSub_mono q n h) id⟩ = fq.app n ⟨s, hs⟩ } := by
    intro q fq hfq0
    have hstep := box_horn_attach bk (walkSub q) d (q + 1) 0
      (show (0 : Fin (q + 3)).val < q + 2 from Nat.succ_pos (q + 1))
      (Or.inl (Nat.succ_ne_zero q)) (altSimplex false (q + 2))
      (isNonDeg_alt false (q + 2))
      (by rw [alt_δ0]; exact isNonDeg_alt true (q + 1))
      (by rw [alt_δ0]; exact alt_true_not_mem_walkSub q)
      (alt_faces_mem_walkSub q) fq
      (fun _ => by
        have he01 : (nerve WalkingIso).map (edge01 (q + 1)).op (altSimplex false (q + 2)) =
            altSimplex false 1 :=
          walkIso_ext fun _ => rfl
        have hm0 : altSimplex false 1 ∈ (walkSub 0).obj (Opposite.op ⦋1⦌) :=
          Subcomplex.mem_ofSimplex_obj _
        refine ⟨Or.inl (he01.symm ▸ hle (Nat.zero_le q) _ hm0), ?_⟩
        have heq_app : fq.app (Opposite.op ⦋1⦌)
            ⟨((nerve WalkingIso).map (edge01 (q + 1)).op (altSimplex false (q + 2)),
              stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)),
              Or.inl (he01.symm ▸ hle (Nat.zero_le q) _ hm0)⟩ =
            f₀.app (Opposite.op ⦋1⦌)
              ⟨(altSimplex false 1,
                stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)),
                Or.inl hm0⟩ := by
          exact (congrArg (fq.app (Opposite.op ⦋1⦌))
            (Subtype.ext (Prod.ext he01 rfl))).trans (hfq0 _ _ (Or.inl hm0))
        rw [heq_app]; exact hiso)
    let f₁ := Classical.choose hstep
    have hf₁ := Classical.choose_spec hstep
    have hsup : walkSub q ⊔ Subcomplex.ofSimplex (altSimplex false (q + 2)) = walkSub (q + 1) :=
      walkSub_sup_eq q
    refine ⟨{ app := fun n => TypeCat.ofHom fun s => f₁.app n ⟨s.1, by rw [hsup]; exact s.2⟩
              naturality := fun {_ _} β => congrArg TypeCat.ofHom (funext fun s =>
                NatTrans.naturality_apply f₁ β ⟨s.1, by rw [hsup]; exact s.2⟩) },
      fun n s hs => hf₁ n s hs⟩
  let seq : ∀ q : ℕ, { fq : (boxSub (walkSub q) d : SSet.{0}) ⟶ E //
      ∀ (n : SimplexCategoryᵒᵖ) (s) (hs : s ∈ (boxSub (walkSub 0) d).obj n),
        fq.app n ⟨s, hs.imp (fun h => hle (Nat.zero_le q) n h) id⟩ = f₀.app n ⟨s, hs⟩ } :=
    Nat.rec ⟨f₀, fun _ _ _ => rfl⟩ fun q prev =>
      let nxt := step q prev.1 prev.2
      ⟨nxt.1, fun n s hs =>
        (nxt.2 n s (hs.imp (fun h => hle (Nat.zero_le q) n h) id)).trans (prev.2 n s hs)⟩
  have hseq_step : ∀ (q : ℕ) (n : SimplexCategoryᵒᵖ) (s)
      (hs : s ∈ (boxSub (walkSub q) d).obj n),
      (seq (q + 1)).1.app n ⟨s, hs.imp (fun h => walkSub_mono q n h) id⟩ =
        (seq q).1.app n ⟨s, hs⟩ := fun q => (step q (seq q).1 (seq q).2).2
  have hseq_le : ∀ {a b : ℕ} (hab : a ≤ b) (n : SimplexCategoryᵒᵖ) (s)
      (hs : s ∈ (boxSub (walkSub a) d).obj n),
      (seq b).1.app n ⟨s, hs.imp (fun h => hle hab n h) id⟩ = (seq a).1.app n ⟨s, hs⟩ := by
    intro a b hab; induction hab with
    | refl => exact fun _ _ _ => rfl
    | @step b hab ih =>
      exact fun n s hs =>
        (hseq_step b n s (hs.imp (fun h => hle hab n h) id)).trans (ih n s hs)
  have hcoh : ∀ (a b : ℕ) (n : SimplexCategoryᵒᵖ) (s)
      (ha : s ∈ (boxSub (walkSub a) d).obj n) (hb : s ∈ (boxSub (walkSub b) d).obj n),
      (seq a).1.app n ⟨s, ha⟩ = (seq b).1.app n ⟨s, hb⟩ := fun a b n s ha hb => by
    rcases le_total a b with h | h
    · exact (hseq_le h n s ha).symm
    · exact hseq_le h n s hb
  refine ⟨{ app := fun n => TypeCat.ofHom fun s =>
              let q := Classical.choose (walkSub_exhaust s.1)
              (seq q).1.app n ⟨s, Or.inl (Classical.choose_spec (walkSub_exhaust s.1))⟩
            naturality := fun {n₁ n₂} β => by
              apply congrArg TypeCat.ofHom; funext s
              let q₁ := Classical.choose (walkSub_exhaust s.1)
              have h₁ : s.1 ∈ (walkSub q₁).obj n₁ := Classical.choose_spec (walkSub_exhaust s.1)
              let s₂ := (nerve WalkingIso ⊗ Δ[d] : SSet.{0}).map β s
              let q₂ := Classical.choose (walkSub_exhaust s₂.1)
              have h₂ : s₂.1 ∈ (walkSub q₂).obj n₂ := Classical.choose_spec (walkSub_exhaust s₂.1)
              exact (hcoh q₂ q₁ n₂ s₂ (Or.inl h₂) (Or.inl ((walkSub q₁).map β h₁))).trans
                (NatTrans.naturality_apply (seq q₁).1 β ⟨s, Or.inl h₁⟩) }, ?_⟩
  apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
  let q := Classical.choose (walkSub_exhaust s.1.1)
  have hq := Classical.choose_spec (walkSub_exhaust s.1.1)
  exact hcoh q 0 n s.1 (Or.inl hq) s.2

/-- Full homotopy-to-walking-isomorphism extension: for ANY simplicial set `A` and quasi-category
`E`, any map `K₀ : A ⊗ walkSub 0 ⟶ E` (i.e. `A ⊗ Δ[1] ⟶ E`) whose component edge at every vertex
`a : A _⦋0⦌` is a quasi-isomorphism in `E` extends to `K : A ⊗ nerve WalkingIso ⟶ E`! -/
lemma walkingIso_prod_extend (bk : BoxKit) {A E : SSet.{0}} [Quasicategory E]
    (K₀ : A ⊗ (walkSub 0 : SSet.{0}) ⟶ E)
    (hiso : ∀ a : A _⦋0⦌, IsQuasiIso (K₀.app (Opposite.op ⦋1⦌)
      (A.σ 0 a, ⟨altSimplex false 1, Subcomplex.mem_ofSimplex_obj _⟩))) :
    ∃ K : A ⊗ nerve WalkingIso ⟶ E,
      (𝟙 A ⊗ₘ (walkSub 0).ι) ≫ K = K₀ := by
  let J := nerve WalkingIso
  let W0 := walkSub 0
  let pSub : A.Subcomplex → (A ⊗ J).Subcomplex := fun U =>
    { obj := fun n => { s | s.1 ∈ U.obj n ∨ s.2 ∈ W0.obj n }
      map := fun β _ hs => hs.imp (fun h => U.map β h) (fun h => W0.map β h) }
  -- Use Zorn over `(U : A.Subcomplex, g : pSub U ⟶ E)` agreeing with `K₀` on `A × W0`!
  let Carrier := { P : Sigma fun U : A.Subcomplex => (pSub U : SSet.{0}) ⟶ E //
    ∀ (n : SimplexCategoryᵒᵖ) (a : A.obj n) (j : J.obj n) (hj : j ∈ W0.obj n),
      P.2.app n ⟨(a, j), Or.inr hj⟩ = K₀.app n (a, ⟨j, hj⟩) }
  let rel : Carrier → Carrier → Prop := fun P Q =>
    ∃ h : P.1.1 ≤ Q.1.1, ∀ (n : SimplexCategoryᵒᵖ) (s) (hs : s ∈ (pSub P.1.1).obj n),
      Q.1.2.app n ⟨s, hs.imp (fun hx => h n hx) id⟩ = P.1.2.app n ⟨s, hs⟩
  let Pbot : Carrier :=
    ⟨⟨⊥, { app := fun n => TypeCat.ofHom fun s =>
             K₀.app n (s.1.1, ⟨s.1.2, s.2.resolve_left id⟩)
           naturality := fun {n₁ _} β => congrArg TypeCat.ofHom (funext fun s =>
             NatTrans.naturality_apply K₀ β
               ((s.1.1, ⟨s.1.2, s.2.resolve_left id⟩) : (A ⊗ (W0 : SSet.{0})).obj n₁)) }⟩,
     fun _ _ _ _ => rfl⟩
  have htrans : ∀ {a b c}, rel a b → rel b c → rel a c :=
    fun ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨le_trans h1 h2, fun n s hs =>
      (e2 n s (hs.imp (fun hx => h1 n hx) id)).trans (e1 n s hs)⟩
  let instPre : Preorder Carrier :=
    { le := rel, le_refl := fun _ => ⟨le_refl _, fun _ _ _ => rfl⟩,
      le_trans := fun _ _ _ => htrans }
  have hchain : ∀ c : Set Carrier, @IsChain Carrier instPre.le c →
      ∃ ub : Carrier, ∀ P ∈ c, rel P ub := fun c hc => by
    by_cases hne : c.Nonempty
    · obtain ⟨Pb, _⟩ := hne
      let U : A.Subcomplex := ⨆ P : c, P.1.1.1
      have hchoose : ∀ {n} {s : (A ⊗ J).obj n},
          s ∈ (pSub U).obj n → s.2 ∉ W0.obj n → ∃ P : c, s.1 ∈ P.1.1.1.obj n := by
        intro n s hs hnw
        rcases hs with hU | hW
        · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU; exact hU
        · exact absurd hW hnw
      have hcoh : ∀ {n} (s : (A ⊗ J).obj n) (P₁ P₂ : c)
          (h₁ : s ∈ (pSub P₁.1.1.1).obj n) (h₂ : s ∈ (pSub P₂.1.1.1).obj n),
          P₁.1.1.2.app n ⟨s, h₁⟩ = P₂.1.1.2.app n ⟨s, h₂⟩ := fun s P₁ P₂ h₁ h₂ => by
        rcases hc.total P₁.2 P₂.2 with ⟨_, e⟩ | ⟨_, e⟩
        · exact (e _ s h₁).symm
        · exact e _ s h₂
      let evalU : ∀ n (s : (pSub U : SSet.{0}).obj n), E.obj n := fun n s =>
        if hW : s.1.2 ∈ W0.obj n then K₀.app n (s.1.1, ⟨s.1.2, hW⟩)
        else (Classical.choose (hchoose s.2 hW)).1.1.2.app n
          ⟨s.1, Or.inl (Classical.choose_spec (hchoose s.2 hW))⟩
      have heval_P : ∀ (P : c) (n) (s) (hs : s ∈ (pSub P.1.1.1).obj n) (hU),
          evalU n ⟨s, hU⟩ = P.1.1.2.app n ⟨s, hs⟩ := fun P n s hs hU => by
        dsimp only [evalU]; split_ifs with hW
        · exact (P.1.2 n s.1 s.2 hW).symm
        · exact hcoh s _ P _ hs
      let gU : (pSub U : SSet.{0}) ⟶ E :=
        { app := fun n => TypeCat.ofHom (evalU n)
          naturality := fun {n₁ n₂} β => by
            apply congrArg TypeCat.ofHom; funext s
            by_cases hW : s.1.2 ∈ W0.obj n₁
            · have hW₂ : J.map β s.1.2 ∈ W0.obj n₂ := W0.map β hW
              have h1 : evalU n₂ ⟨(A ⊗ J).map β s.1, (pSub U).map β s.2⟩ =
                  K₀.app n₂ ((A.map β s.1.1, ⟨J.map β s.1.2, hW₂⟩) :
                    (A ⊗ (W0 : SSet.{0})).obj n₂) := dif_pos hW₂
              have h2 : evalU n₁ s = K₀.app n₁ ((s.1.1, ⟨s.1.2, hW⟩) :
                  (A ⊗ (W0 : SSet.{0})).obj n₁) := dif_pos hW
              exact h1.trans ((NatTrans.naturality_apply K₀ β
                ((s.1.1, ⟨s.1.2, hW⟩) : (A ⊗ (W0 : SSet.{0})).obj n₁)).trans
                (congrArg (E.map β) h2.symm))
            · let P := Classical.choose (hchoose s.2 hW)
              have hP : s.1.1 ∈ P.1.1.1.obj n₁ := Classical.choose_spec (hchoose s.2 hW)
              exact (heval_P P n₂ ((A ⊗ J).map β s.1)
                (Or.inl (show A.map β s.1.1 ∈ P.1.1.1.obj n₂ from P.1.1.1.map β hP)) _).trans
                ((NatTrans.naturality_apply P.1.1.2 β ⟨s.1, Or.inl hP⟩).trans
                  (congrArg (E.map β) (heval_P P n₁ s.1 (Or.inl hP) _).symm)) }
      exact ⟨⟨⟨U, gU⟩, fun n a j hj => dif_pos hj⟩,
        fun P hP => ⟨le_iSup (fun Q : c => Q.1.1.1) ⟨P, hP⟩,
          fun n s hs => heval_P ⟨P, hP⟩ n s hs _⟩⟩
    · exact ⟨Pbot, fun P hP => absurd ⟨P, hP⟩ hne⟩
  obtain ⟨M, _, hmax⟩ := @zorn_le_nonempty₀ Carrier instPre Set.univ
    (fun c _ hc _ _ => let ⟨ub, hub⟩ := hchain c hc; ⟨ub, Set.mem_univ _, hub⟩)
    Pbot (Set.mem_univ _)
  -- Show `M.1.1 = ⊤`!
  have htop : ∀ (n : SimplexCategoryᵒᵖ) (a : A.obj n), a ∈ M.1.1.obj n := by
    by_contra hnot; push Not at hnot
    have hex : ∃ d : ℕ, ∃ σ : A _⦋d⦌, σ ∉ M.1.1.obj (Opposite.op ⦋d⦌) := by
      obtain ⟨n, a, ha⟩ := hnot
      induction n using Opposite.rec with | op m => exact ⟨m.len, a, ha⟩
    let d := Nat.find hex
    obtain ⟨σ, hσ_not⟩ := Nat.find_spec hex
    have hmin : ∀ ⦃q : ℕ⦄, q < d → ∀ z : A _⦋q⦌, z ∈ M.1.1.obj (Opposite.op ⦋q⦌) := by
      intro q hq z; by_contra hz; exact Nat.find_min hex hq ⟨z, hz⟩
    have hσ_nd : IsNonDeg σ := fun _ hq β z he => hσ_not (he ▸ M.1.1.map β.op (hmin hq z))
    have hbdry : ∀ {n : SimplexCategory} (α : n ⟶ ⦋d⦌),
        ¬ Function.Surjective α.toOrderHom → A.map α.op σ ∈ M.1.1.obj (Opposite.op n) := by
      intro n α hns
      have hgen : ∀ (d' : ℕ) (σ' : A _⦋d'⦌),
          (∀ ⦃q : ℕ⦄, q < d' → ∀ z : A _⦋q⦌, z ∈ M.1.1.obj (Opposite.op ⦋q⦌)) →
          ∀ (α' : n ⟶ ⦋d'⦌), ¬ Function.Surjective α'.toOrderHom →
            A.map α'.op σ' ∈ M.1.1.obj (Opposite.op n) := by
        intro d' σ' hm' α' hns'
        cases d' with
        | zero =>
          exact absurd (fun j => ⟨0, Fin.ext (by
            have : j.val < 1 := j.isLt
            have : (α'.toOrderHom 0).val < 1 := (α'.toOrderHom 0).isLt; omega)⟩) hns'
        | succ r =>
          have hmiss : ∃ j : Fin (r + 2), ∀ t, α'.toOrderHom t ≠ j := by
            by_contra h; apply hns'; intro j; by_contra hj
            exact h ⟨j, fun t ht => hj ⟨t, ht⟩⟩
          obtain ⟨j, hj⟩ := hmiss
          let α₀ : n ⟶ ⦋r⦌ := SimplexCategory.Hom.mk
            { toFun := fun t =>
                if h : (α'.toOrderHom t).val < j.val then
                  ⟨(α'.toOrderHom t).val, show _ < r + 1 by have : j.val < r + 2 := j.isLt; omega⟩
                else ⟨(α'.toOrderHom t).val - 1, show _ < r + 1 by
                  have : (α'.toOrderHom t).val < r + 2 := (α'.toOrderHom t).isLt
                  have : (α'.toOrderHom t).val ≠ j.val := fun e => hj t (Fin.ext e); omega⟩
              monotone' := fun a b hab => by
                have : (α'.toOrderHom a).val ≤ (α'.toOrderHom b).val := α'.toOrderHom.monotone hab
                have : (α'.toOrderHom a).val ≠ j.val := fun e => hj a (Fin.ext e)
                have : (α'.toOrderHom b).val ≠ j.val := fun e => hj b (Fin.ext e)
                rw [Fin.le_def]
                by_cases ha : (α'.toOrderHom a).val < j.val <;>
                  by_cases hb : (α'.toOrderHom b).val < j.val <;>
                  simp [ha, hb] <;> omega }
          have hfac : α₀ ≫ SimplexCategory.δ j = α' := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
            change (j.succAbove (α₀.toOrderHom t)).val = (α'.toOrderHom t).val
            have hne : (α'.toOrderHom t).val ≠ j.val := fun e => hj t (Fin.ext e)
            by_cases h : (α'.toOrderHom t).val < j.val
            · have hαt : (α₀.toOrderHom t).val = (α'.toOrderHom t).val :=
                congrArg Fin.val (dif_pos h)
              have hlt : (α₀.toOrderHom t).castSucc < j := Fin.lt_def.mpr (by rw [Fin.val_castSucc, hαt]; exact h)
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc, hαt]
            · have hαt : (α₀.toOrderHom t).val = (α'.toOrderHom t).val - 1 :=
                congrArg Fin.val (dif_neg h)
              have hle : j ≤ (α₀.toOrderHom t).castSucc := Fin.le_def.mpr (by rw [Fin.val_castSucc, hαt]; omega)
              rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ, hαt]; omega
          rw [← hfac, op_comp, Functor.map_comp_apply]
          exact M.1.1.map _ (hm' (Nat.lt_succ_self r) (A.δ j σ'))
      exact hgen d σ hmin α hns
    have hpull : ∀ {n : SimplexCategoryᵒᵖ} (s : (boxSub W0 d : SSet.{0}).obj n),
        ((A.map (stdSimplex.objEquiv s.1.2).op σ, s.1.1) : (A ⊗ J).obj n) ∈
          (pSub M.1.1).obj n := fun s =>
      s.2.elim (fun hW => Or.inr hW) (fun hB => Or.inl (hbdry _ ((bk.mem_bdry _).mp
        (by rw [Equiv.symm_apply_apply]; exact hB))))
    let f₀ : (boxSub W0 d : SSet.{0}) ⟶ E :=
      { app := fun n => TypeCat.ofHom fun s =>
          M.1.2.app n ⟨(A.map (stdSimplex.objEquiv s.1.2).op σ, s.1.1), hpull s⟩
        naturality := fun {_ _} β => by
          apply congrArg TypeCat.ofHom; funext s
          refine Eq.trans ?_ (NatTrans.naturality_apply M.1.2 β
            ⟨(A.map (stdSimplex.objEquiv s.1.2).op σ, s.1.1), hpull s⟩)
          exact congrArg (M.1.2.app _) (Subtype.ext
            (Prod.ext (Functor.map_comp_apply A (stdSimplex.objEquiv s.1.2).op β σ) rfl)) }
    have hf₀_iso : IsQuasiIso (f₀.app (Opposite.op ⦋1⦌)
        ⟨(altSimplex false 1, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)),
          Or.inl (Subcomplex.mem_ofSimplex_obj _)⟩) := by
      let v0 : ⦋0⦌ ⟶ ⦋d⦌ := SimplexCategory.const ⦋0⦌ ⦋d⦌ 0
      have hc : SimplexCategory.const ⦋1⦌ ⦋d⦌ 0 = SimplexCategory.σ 0 ≫ v0 := rfl
      have h1 : f₀.app (Opposite.op ⦋1⦌)
          ⟨(altSimplex false 1, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)),
            Or.inl (Subcomplex.mem_ofSimplex_obj _)⟩ =
          K₀.app (Opposite.op ⦋1⦌)
            (A.σ 0 (A.map v0.op σ), ⟨altSimplex false 1, Subcomplex.mem_ofSimplex_obj _⟩) := by
        refine (M.2 (Opposite.op ⦋1⦌) _ _ (Subcomplex.mem_ofSimplex_obj _)).trans ?_
        refine congrArg (fun x => K₀.app (Opposite.op ⦋1⦌)
          ((x, ⟨altSimplex false 1, Subcomplex.mem_ofSimplex_obj _⟩) :
            (A ⊗ (W0 : SSet.{0})) _⦋1⦌)) ?_
        have hev := Equiv.apply_symm_apply stdSimplex.objEquiv.{0}
          (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)
        exact (congrArg (fun k : ⦋1⦌ ⟶ ⦋d⦌ => A.map k.op σ) (hev.trans hc)).trans
          (Functor.map_comp_apply A v0.op (SimplexCategory.σ 0).op σ)
      rw [h1]; exact hiso (A.map v0.op σ)
    obtain ⟨w, hw⟩ := walk_box_extend bk d f₀ hf₀_iso
    let U' : A.Subcomplex := M.1.1 ⊔ Subcomplex.ofSimplex σ
    have hexα : ∀ {n : SimplexCategoryᵒᵖ} (s : (pSub U' : SSet.{0}).obj n),
        s.1 ∉ (pSub M.1.1).obj n → ∃ α : n.unop ⟶ ⦋d⦌, A.map α.op σ = s.1.1 := by
      intro n s hns
      rcases s.2 with (hM | hS) | hW
      · exact absurd (Or.inl hM) hns
      · exact (Subcomplex.mem_ofSimplex_obj_iff σ s.1.1).mp hS
      · exact absurd (Or.inr hW) hns
    let appU' : ∀ n (s : (pSub U' : SSet.{0}).obj n), E.obj n := fun n s =>
      if hs : s.1 ∈ (pSub M.1.1).obj n then M.1.2.app n ⟨s.1, hs⟩
      else w.app n (s.1.2, stdSimplex.objEquiv.symm (Classical.choose (hexα s hs)))
    have happ_σ : ∀ {n : SimplexCategoryᵒᵖ} (α : n.unop ⟶ ⦋d⦌) (j : J.obj n) (hU'),
        appU' n ⟨(A.map α.op σ, j), hU'⟩ = w.app n (j, stdSimplex.objEquiv.symm α) := by
      intro n α j hU'
      dsimp only [appU']; split_ifs with hs
      · have hB : (j, stdSimplex.objEquiv.symm α) ∈ (boxSub W0 d).obj n := by
          rcases hs with hM | hW
          · right; rw [bk.mem_bdry]; intro hsurj
            obtain ⟨ι, hι⟩ := bk.surj_sec α hsurj
            have h1 : A.map ι.op (A.map α.op σ) ∈ M.1.1.obj (Opposite.op ⦋d⦌) := M.1.1.map ι.op hM
            rw [← Functor.map_comp_apply, ← op_comp, hι, op_id, A.map_id] at h1
            exact hσ_not h1
          · exact Or.inl hW
        exact (congrArg (fun k => k.app n ⟨(j, stdSimplex.objEquiv.symm α), hB⟩) hw).symm
      · have hsp : A.map (Classical.choose (hexα ⟨(A.map α.op σ, j), hU'⟩ hs)).op σ =
            A.map α.op σ := Classical.choose_spec (hexα ⟨(A.map α.op σ, j), hU'⟩ hs)
        have hsurj : Function.Surjective
            (Classical.choose (hexα ⟨(A.map α.op σ, j), hU'⟩ hs)).toOrderHom := by
          by_contra hns; exact hs (Or.inl (hsp ▸ hbdry _ hns))
        rw [bk.ez_map hσ_nd hsurj hsp]
    let gU' : (pSub U' : SSet.{0}) ⟶ E :=
      { app := fun n => TypeCat.ofHom (appU' n)
        naturality := fun {n₁ n₂} β => by
          apply congrArg TypeCat.ofHom; funext s
          change appU' n₂ ⟨(A ⊗ J).map β s.1, _⟩ = E.map β (appU' n₁ s)
          by_cases hs : s.1 ∈ (pSub M.1.1).obj n₁
          · have hs₂ : (A ⊗ J).map β s.1 ∈ (pSub M.1.1).obj n₂ := (pSub M.1.1).map β hs
            dsimp only [appU']; rw [dif_pos hs₂, dif_pos hs]
            exact NatTrans.naturality_apply M.1.2 β ⟨s.1, hs⟩
          · obtain ⟨α, hα⟩ := hexα s hs
            have hm1 : ((A.map α.op σ, s.1.2) : (A ⊗ J).obj n₁) ∈ (pSub U').obj n₁ :=
              Or.inl (Or.inr ((Subcomplex.mem_ofSimplex_obj_iff σ _).mpr ⟨α, rfl⟩))
            have he1 : s = ⟨(A.map α.op σ, s.1.2), hm1⟩ := Subtype.ext (Prod.ext hα.symm rfl)
            have hm2 : ((A.map (β.unop ≫ α).op σ, J.map β s.1.2) : (A ⊗ J).obj n₂) ∈
                (pSub U').obj n₂ :=
              Or.inl (Or.inr ((Subcomplex.mem_ofSimplex_obj_iff σ _).mpr ⟨β.unop ≫ α, rfl⟩))
            have he2 : (⟨(A ⊗ J).map β s.1, (pSub U').map β s.2⟩ : (pSub U' : SSet.{0}).obj n₂) =
                ⟨(A.map (β.unop ≫ α).op σ, J.map β s.1.2), hm2⟩ :=
              Subtype.ext (Prod.ext
                ((congrArg (A.map β) hα.symm).trans (Functor.map_comp_apply A α.op β σ).symm) rfl)
            exact ((congrArg (appU' n₂) he2).trans (happ_σ (β.unop ≫ α) _ _)).trans
              ((NatTrans.naturality_apply w β
                ((s.1.2, stdSimplex.objEquiv.symm α) : (J ⊗ Δ[d]).obj n₁)).trans
                (congrArg (E.map β) ((congrArg (appU' n₁) he1).trans (happ_σ α _ _)).symm)) }
    let M' : Carrier := ⟨⟨U', gU'⟩, fun n a j hj =>
      (dif_pos (show ((a, j) : (A ⊗ J).obj n) ∈ (pSub M.1.1).obj n from Or.inr hj)).trans
        (M.2 n a j hj)⟩
    have hleM : rel M M' := ⟨le_sup_left, fun _ _ hs => dif_pos hs⟩
    have hgeM : rel M' M := hmax.le_of_ge (Set.mem_univ M') hleM
    exact hσ_not (hgeM.1 (Opposite.op ⦋d⦌) (Or.inr (Subcomplex.mem_ofSimplex_obj σ)))
  refine ⟨{ app := fun n => TypeCat.ofHom fun s => M.1.2.app n ⟨s, Or.inl (htop n s.1)⟩
            naturality := fun {_ _} β => congrArg TypeCat.ofHom (funext fun s =>
              NatTrans.naturality_apply M.1.2 β ⟨s, Or.inl (htop _ s.1)⟩) }, ?_⟩
  apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
  exact M.2 n s.1 s.2.1 s.2.2

end M4A

namespace M4B1
open M5 M12 M3 M4A
lemma z2Add_mid (a b c : Bool) : z2Add a c = z2Add (z2Add a b) (z2Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma m2Hom_ext {x y : M2} {f g : x ⟶ y} (h : f.bit = g.bit) : f = g := by
  cases f; cases g; cases h; rfl

def WM2 : MorphismProperty M2 := fun _ _ _ => True

structure M2Kit where
  box_attach : ∀ {X E : SSet.{0}} [Quasicategory E]
    (A : X.Subcomplex) (d q : ℕ) (p : Fin (q + 2)) (_ : p.val < q + 1)
    (_ : q ≠ 0 ∨ d ≠ 0) (τ : X _⦋q + 1⦌),
    IsNonDeg τ → IsNonDeg (X.δ p τ) → X.δ p τ ∉ A.obj (Opposite.op ⦋q⦌) →
    (∀ (j : Fin (q + 2)), j ≠ p → X.δ j τ ∈ A.obj (Opposite.op ⦋q⦌)) →
    ∀ (f₀ : (boxSub A d : SSet.{0}) ⟶ E),
    (p = 0 →
      ∃ hmem : ((X.map (edge01 q).op τ,
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)) :
          (X ⊗ Δ[d] : SSet.{0}) _⦋1⦌) ∈ (boxSub A d).obj (Opposite.op ⦋1⦌),
        IsQuasiIso (f₀.app (Opposite.op ⦋1⦌) ⟨_, hmem⟩)) →
    ∃ f₁ : (boxSub (A ⊔ Subcomplex.ofSimplex τ) d : SSet.{0}) ⟶ E,
      ∀ (n : SimplexCategoryᵒᵖ) (s : (X ⊗ Δ[d] : SSet.{0}).obj n)
        (hs : s ∈ (boxSub A d).obj n),
        f₁.app n ⟨s, hs.imp Or.inl id⟩ = f₀.app n ⟨s, hs⟩
  horn_attach : ∀ {X Y : SSet.{0}} (A : X.Subcomplex) {q : ℕ}
    (p : Fin (q + 2)) (τ : X _⦋q + 1⦌),
    IsNonDeg τ → IsNonDeg (X.δ p τ) → X.δ p τ ∉ A.obj (Opposite.op ⦋q⦌) →
    (hfaces : ∀ (j : Fin (q + 2)), j ≠ p → X.δ j τ ∈ A.obj (Opposite.op ⦋q⦌)) →
    ∀ (f₀ : (A : SSet.{0}) ⟶ Y) (w : Y _⦋q + 1⦌),
    (∀ (j : Fin (q + 2)) (hj : j ≠ p),
      Y.δ j w = f₀.app (Opposite.op ⦋q⦌) ⟨X.δ j τ, hfaces j hj⟩) →
    ∃ f₁ : ((A ⊔ Subcomplex.ofSimplex τ : X.Subcomplex) : SSet.{0}) ⟶ Y,
      (∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ A.obj n),
        f₁.app n ⟨x, Or.inl hx⟩ = f₀.app n ⟨x, hx⟩) ∧
      f₁.app (Opposite.op ⦋q + 1⦌) ⟨τ, Or.inr (Subcomplex.mem_ofSimplex_obj τ)⟩ = w
  sm_eq_δ : ∀ {q : ℕ} (α : ⦋q⦌ ⟶ ⦋q + 1⦌), StrictMono α.toOrderHom →
    ∃ j : Fin (q + 2), α = SimplexCategory.δ j
  nd_sm : ∀ {X : SSet.{0}} {r m : ℕ} {x : X _⦋r⦌} {y : X _⦋m⦌} {α : ⦋r⦌ ⟶ ⦋m⦌},
    IsNonDeg x → X.map α.op y = x → StrictMono α.toOrderHom
  mem_bdry : ∀ {d : ℕ} {n : SimplexCategory} (α : n ⟶ ⦋d⦌),
    stdSimplex.objEquiv.{0}.symm α ∈ (boundary.{0} d).obj (Opposite.op n) ↔
      ¬ Function.Surjective α.toOrderHom
  qiso_id : ∀ {Q : SSet.{0}} (x : Q _⦋0⦌), IsQuasiIso (Q.σ 0 x)
  qiso_2of3 : ∀ {Q : SSet.{0}} [Quasicategory Q] (σ : Q _⦋2⦌),
    (IsQuasiIso (Q.δ 2 σ) → IsQuasiIso (Q.δ 0 σ) → IsQuasiIso (Q.δ 1 σ)) ∧
    (IsQuasiIso (Q.δ 2 σ) → IsQuasiIso (Q.δ 1 σ) → IsQuasiIso (Q.δ 0 σ)) ∧
    (IsQuasiIso (Q.δ 0 σ) → IsQuasiIso (Q.δ 1 σ) → IsQuasiIso (Q.δ 2 σ))
  nerve_inv_iff : ∀ {C : Type} [SmallCategory C] {E : SSet.{0}} [Quasicategory E]
    (φ : nerve C ⟶ E) {X Y : C} (w : X ⟶ Y),
    IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
      hoFunctor.map φ).toFunctor.map w) ↔
      IsQuasiIso (φ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ w))

/-! ### 1. The 3-Nat discrete Morse pairing of `nerve M₂ \ nerve C₂` -/

lemma nerveM2_ext {q : ℕ} {c₁ c₂ : (nerve M2) _⦋q⦌}
    (hobj : ∀ i : Fin (q + 1), c₁.obj i = c₂.obj i)
    (hmap : ∀ (i j : Fin (q + 1)) (hij : i ≤ j),
      (c₁.map (homOfLE hij)).bit = (c₂.map (homOfLE hij)).bit) : c₁ = c₂ := by
  refine CategoryTheory.Functor.ext hobj fun i j f => ?_
  have hij : i ≤ j := leOfHom f
  have hf : f = homOfLE hij := Subsingleton.elim _ _
  subst hf; apply m2Hom_ext
  have hbit_eq : ∀ {x y x' y' : M2} (hx : x = x') (hy : y = y') (u : x' ⟶ y'),
      (eqToHom hx ≫ u ≫ eqToHom hy.symm).bit = u.bit := by
    rintro _ _ _ _ rfl rfl u; simp
  exact (hmap i j hij).trans (hbit_eq (hobj i) (hobj j) _).symm

def nerveC2Sub : (nerve M2).Subcomplex where
  obj n := { c | ∀ i : Fin (n.unop.len + 1), (c.obj i).isSome = true }
  map β _ hc i := hc (β.unop.toOrderHom i)

structure M2Code where
  r : ℕ
  v : Fin r → ℕ
  hv : StrictMono v
  e : Fin r → Bool
  s : ℕ

lemma m2Code_ext {a b : M2Code} (hr : a.r = b.r) (hs : a.s = b.s)
    (hv : ∀ (i : ℕ) (hi : i < a.r), a.v ⟨i, hi⟩ = b.v ⟨i, hr ▸ hi⟩)
    (he : ∀ (i : ℕ) (hi : i < a.r), a.e ⟨i, hi⟩ = b.e ⟨i, hr ▸ hi⟩) : a = b := by
  cases a with | mk ra va hva ea sa =>
  cases b with | mk rb vb hvb eb sb =>
  dsimp at hr hs hv he; subst hr hs
  have hve : va = vb := funext fun i => hv i.val i.isLt
  have hee : ea = eb := funext fun i => he i.val i.isLt
  subst hve hee; rfl

def M2Code.dim (c : M2Code) : ℕ := c.r + c.s

def M2Code.vobj (c : M2Code) (i : Fin (c.dim + 1)) : M2 :=
  if h : i.val < c.r then some (c.v ⟨i.val, h⟩) else none

def M2Code.vbit (c : M2Code) (i : Fin (c.dim + 1)) : Bool :=
  if h : i.val < c.r then c.e ⟨i.val, h⟩ else ((i.val - c.r) % 2 == 1)

def M2Code.simplex (c : M2Code) : (nerve M2) _⦋c.dim⦌ where
  obj := c.vobj
  map {i j} f :=
    ⟨z2Add (c.vbit i) (c.vbit j), by
      have hij : i.val ≤ j.val := leOfHom f
      dsimp only [M2Code.vobj, M2Code.vbit]
      by_cases hi : i.val < c.r
      · by_cases hj : j.val < c.r
        · rw [dif_pos hi, dif_pos hj, dif_pos hi, dif_pos hj]
          rcases Nat.eq_or_lt_of_le hij with he | hlt
          · have hfe : (⟨i.val, hi⟩ : Fin c.r) = ⟨j.val, hj⟩ := Fin.ext he
            rw [hfe]; exact Or.inr ⟨rfl, z2Add_self _⟩
          · exact Or.inl (c.hv (Fin.lt_def.mpr hlt))
        · rw [dif_pos hi, dif_neg hj]; exact trivial
      · have hj : ¬ j.val < c.r := by omega
        rw [dif_neg hi, dif_neg hj]; exact trivial⟩
  map_id i := m2Hom_ext (z2Add_self _)
  map_comp {i j k} _ _ := m2Hom_ext (z2Add_mid (c.vbit i) (c.vbit j) (c.vbit k))

lemma m2Code_not_adj_id (c : M2Code) (i : Fin c.dim) :
    ¬ (c.vobj i.castSucc = c.vobj i.succ ∧
      z2Add (c.vbit i.castSucc) (c.vbit i.succ) = false) := by
  rintro ⟨ho, hb⟩
  dsimp only [M2Code.vobj, M2Code.vbit, Fin.val_castSucc, Fin.val_succ] at ho hb
  by_cases hi : i.val < c.r
  · by_cases hi1 : i.val + 1 < c.r
    · rw [dif_pos hi, dif_pos hi1] at ho
      have hlt : c.v ⟨i.val, hi⟩ < c.v ⟨i.val + 1, hi1⟩ :=
        @c.hv ⟨i.val, hi⟩ ⟨i.val + 1, hi1⟩ (Nat.lt_succ_self i.val)
      exact Nat.ne_of_lt hlt (Option.some.inj ho)
    · rw [dif_pos hi, dif_neg hi1] at ho; exact nomatch ho
  · have hi1 : ¬ i.val + 1 < c.r := by omega
    rw [dif_neg hi, dif_neg hi1] at hb
    have hsub : i.val + 1 - c.r = (i.val - c.r) + 1 := by omega
    rw [hsub] at hb
    rcases Nat.mod_two_eq_zero_or_one (i.val - c.r) with hm | hm
    · have hm2 : (i.val - c.r + 1) % 2 = 1 := by omega
      rw [hm, hm2] at hb; exact Bool.false_ne_true hb.symm
    · have hm2 : (i.val - c.r + 1) % 2 = 0 := by omega
      rw [hm, hm2] at hb; exact Bool.false_ne_true hb.symm

lemma m2Code_isNonDeg (c : M2Code) : IsNonDeg c.simplex := by
  intro q hq β z heq
  have hsm : StrictMono β.toOrderHom := by
    intro a b hab
    apply lt_of_le_of_ne (β.toOrderHom.monotone (le_of_lt hab))
    intro he
    let i : Fin c.dim := ⟨a.val, by
      have : b.val < c.dim + 1 := b.isLt; have : a.val < b.val := hab; omega⟩
    have hbi : β.toOrderHom i.castSucc = β.toOrderHom i.succ :=
      le_antisymm (β.toOrderHom.monotone (Fin.castSucc_le_succ i))
        (le_trans (β.toOrderHom.monotone (Fin.le_def.mpr (show a.val + 1 ≤ b.val from hab)))
          (le_of_eq he.symm))
    apply m2Code_not_adj_id c i
    refine ⟨?_, ?_⟩
    · change c.simplex.obj i.castSucc = c.simplex.obj i.succ
      rw [← heq]; exact congrArg z.obj hbi
    · change (c.simplex.map (homOfLE (Fin.castSucc_le_succ i))).bit = false
      rw [← heq]
      change (z.map (homOfLE (β.toOrderHom.monotone (Fin.castSucc_le_succ i)))).bit = false
      have : ∀ {u v : Fin (q + 1)} (huv : u ≤ v), u = v → (z.map (homOfLE huv)).bit = false := by
        rintro u _ _ rfl
        have : homOfLE (le_refl u) = 𝟙 u := rfl
        rw [this, z.map_id]; rfl
      exact this _ hbi
  have := Fintype.card_le_of_injective β.toOrderHom hsm.injective
  simp only [Fintype.card_fin] at this; omega

lemma m2Code_not_mem_c2 (c : M2Code) :
    c.simplex ∉ nerveC2Sub.obj (Opposite.op ⦋c.dim⦌) := by
  intro h
  have hl := h (Fin.last c.dim)
  change (c.vobj (Fin.last c.dim)).isSome = true at hl
  dsimp only [M2Code.vobj, Fin.val_last] at hl
  rw [dif_neg (show ¬ c.dim < c.r by dsimp [M2Code.dim]; omega)] at hl
  exact Bool.false_ne_true hl

lemma m2Code_inj_of_simplex {a b : M2Code} (hd : a.dim = b.dim)
    (hobj : ∀ (i : ℕ) (hi : i < a.dim + 1),
      a.vobj ⟨i, hi⟩ = b.vobj ⟨i, by omega⟩)
    (hmap : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < a.dim + 1),
      z2Add (a.vbit ⟨i, by omega⟩) (a.vbit ⟨j, hj⟩) =
      z2Add (b.vbit ⟨i, by omega⟩) (b.vbit ⟨j, by omega⟩)) : a = b := by
  have hr : a.r = b.r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := hobj a.r (show a.r < a.dim + 1 by dsimp [M2Code.dim]; omega)
      dsimp only [M2Code.vobj] at h
      rw [dif_neg (lt_irrefl _), dif_pos hlt] at h; exact nomatch h
    · have h := hobj b.r (show b.r < a.dim + 1 by dsimp [M2Code.dim] at hd ⊢; omega)
      dsimp only [M2Code.vobj] at h
      rw [dif_pos hlt, dif_neg (lt_irrefl _)] at h; exact nomatch h
  have hs : a.s = b.s := by dsimp [M2Code.dim] at hd; omega
  refine m2Code_ext hr hs (fun i hi => ?_) (fun i hi => ?_)
  · have h := hobj i (by dsimp [M2Code.dim]; omega)
    dsimp only [M2Code.vobj] at h
    rw [dif_pos hi, dif_pos (hr ▸ hi)] at h; exact Option.some.inj h
  · have h := hmap i a.r (Nat.le_of_lt hi) (by dsimp [M2Code.dim]; omega)
    dsimp only [M2Code.vbit] at h
    have hrb : ¬ a.r < b.r := by omega
    rw [dif_pos hi, dif_neg (lt_irrefl _), dif_pos (hr ▸ hi), dif_neg hrb] at h
    simp only [hr, Nat.sub_self] at h
    have hf : (0 % 2 == 1) = false := rfl
    rw [hf, z2Add_false, z2Add_false] at h; exact h

/-- Every simplex of `nerve M₂` outside `nerveC2Sub` factors through a unique `M2Code.simplex`. -/
lemma m2_factor : ∀ (q : ℕ) (x : (nerve M2) _⦋q⦌),
    x ∉ nerveC2Sub.obj (Opposite.op ⦋q⦌) →
    ∃ (c : M2Code) (α : ⦋q⦌ ⟶ ⦋c.dim⦌),
      Function.Surjective α.toOrderHom ∧ (nerve M2).map α.op c.simplex = x
  | q, x, hx => by
    by_cases hdeg : ∃ i : Fin q,
        x.obj i.castSucc = x.obj i.succ ∧
        (x.map (homOfLE (Fin.castSucc_le_succ i))).bit = false
    · cases q with
      | zero => obtain ⟨i, _⟩ := hdeg; exact Fin.elim0 i
      | succ q' =>
        obtain ⟨i, ho, hb⟩ := hdeg
        let y : (nerve M2) _⦋q'⦌ := (nerve M2).δ i.castSucc x
        have hy_eq : (nerve M2).σ i y = x := by
          have hsc : ∀ t : Fin (q' + 2),
              i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom t) =
                if t = i.castSucc then i.succ else t := fun t => by
            change i.castSucc.succAbove (i.predAbove t) = _
            by_cases hlt : t < i.castSucc
            · have hne : t ≠ i.castSucc := ne_of_lt hlt
              rw [if_neg hne]
              have hle : t ≤ i.castSucc := le_of_lt hlt
              have hp : (i.predAbove t).castSucc < i.castSucc := by
                rw [Fin.lt_def, Fin.val_castSucc, Fin.predAbove_of_le_castSucc i t hle]
                exact hlt
              rw [Fin.succAbove_of_castSucc_lt _ _ hp]
              apply Fin.ext; simp [Fin.predAbove_of_le_castSucc i t hle]
            · by_cases he : t = i.castSucc
              · subst he; rw [if_pos rfl]
                have hle : i.castSucc ≤ (i.predAbove i.castSucc).castSucc := by
                  rw [Fin.le_def, Fin.val_castSucc, Fin.predAbove_of_le_castSucc i _ (le_refl _)]
                  exact le_refl i.val
                rw [Fin.succAbove_of_le_castSucc _ _ hle]
                apply Fin.ext; simp [Fin.predAbove_of_le_castSucc i _ (le_refl _)]
              · rw [if_neg he]
                have hgt : i.castSucc < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm he)
                have hp : i.castSucc ≤ (i.predAbove t).castSucc := by
                  rw [Fin.le_def, Fin.val_castSucc, Fin.predAbove_of_castSucc_lt i t hgt]
                  have : i.val + 1 ≤ t.val := hgt
                  simp [Fin.val_pred]; omega
                rw [Fin.succAbove_of_le_castSucc _ _ hp]
                apply Fin.ext
                have : i.val + 1 ≤ t.val := hgt
                simp [Fin.predAbove_of_castSucc_lt i t hgt]
          refine nerveM2_ext (fun t => ?_) (fun a b hab => ?_)
          · change x.obj (i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom t)) = x.obj t
            rw [hsc t]; split_ifs with ht
            · subst ht; exact ho.symm
            · rfl
          · change (x.map (homOfLE _)).bit = (x.map (homOfLE hab)).bit
            have hbit_shift : ∀ (u : Fin (q' + 2))
                (h : u ≤ i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom u)),
                (x.map (homOfLE h)).bit = false := fun u h => by
              by_cases hu : u = i.castSucc
              · subst hu
                have he : i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom i.castSucc) =
                    i.succ := by rw [hsc, if_pos rfl]
                have : ∀ (v : Fin (q' + 2)) (hv : v = i.succ) (h' : i.castSucc ≤ v),
                    (x.map (homOfLE h')).bit = false := by rintro _ rfl _; exact hb
                exact this _ he h
              · have he : i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom u) = u := by
                  rw [hsc, if_neg hu]
                have : ∀ (v : Fin (q' + 2)), v = u → ∀ (h' : u ≤ v),
                    (x.map (homOfLE h')).bit = false := by
                  rintro _ rfl _; change (x.map (𝟙 _)).bit = false; rw [x.map_id]; rfl
                exact this _ he h
            have hle_a : a ≤ i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom a) := by
              rw [hsc a]; split_ifs with ha
              · subst ha; exact Fin.castSucc_le_succ i
              · exact le_refl a
            have hle_b : b ≤ i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom b) := by
              rw [hsc b]; split_ifs with hb'
              · subst hb'; exact Fin.castSucc_le_succ i
              · exact le_refl b
            have hle_ab : i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom a) ≤
                i.castSucc.succAbove ((SimplexCategory.σ i).toOrderHom b) :=
              (SimplexCategory.δ i.castSucc).toOrderHom.monotone
                ((SimplexCategory.σ i).toOrderHom.monotone hab)
            have hsq : x.map (homOfLE hle_a) ≫ x.map (homOfLE hle_ab) =
                x.map (homOfLE hab) ≫ x.map (homOfLE hle_b) := by
              rw [← x.map_comp, ← x.map_comp]; rfl
            have hsqb := congrArg M2Hom.bit hsq
            change z2Add (x.map (homOfLE hle_a)).bit (x.map (homOfLE hle_ab)).bit =
              z2Add (x.map (homOfLE hab)).bit (x.map (homOfLE hle_b)).bit at hsqb
            rw [hbit_shift a hle_a, hbit_shift b hle_b, false_z2Add, z2Add_false] at hsqb
            exact hsqb
        have hy_not : y ∉ nerveC2Sub.obj (Opposite.op ⦋q'⦌) := fun hy =>
          hx (hy_eq ▸ nerveC2Sub.map (SimplexCategory.σ i).op hy)
        obtain ⟨c, α₀, hsurj₀, hfac₀⟩ := m2_factor q' y hy_not
        have hσ_surj : Function.Surjective (SimplexCategory.σ i).toOrderHom := fun t =>
          ⟨i.castSucc.succAbove t, by
            change i.predAbove (i.castSucc.succAbove t) = t
            by_cases ht : t.castSucc < i.castSucc
            · rw [Fin.succAbove_of_castSucc_lt _ _ ht,
                Fin.predAbove_of_le_castSucc _ _ (le_of_lt ht)]; rfl
            · have hle : i.castSucc ≤ t.castSucc := le_of_not_gt ht
              rw [Fin.succAbove_of_le_castSucc _ _ hle,
                Fin.predAbove_of_castSucc_lt _ _ (lt_of_le_of_lt hle (Fin.castSucc_lt_succ (i := t)))]
              exact Fin.pred_succ t⟩
        refine ⟨c, SimplexCategory.σ i ≫ α₀, fun z => by
          obtain ⟨t, rfl⟩ := hsurj₀ z; obtain ⟨u, hu⟩ := hσ_surj t
          exact ⟨u, congrArg α₀.toOrderHom hu⟩, ?_⟩
        · rw [op_comp, Functor.map_comp_apply, hfac₀]; exact hy_eq
    · -- Non-degenerate: build the exact `M2Code`!
      have hex_none : ∃ r : ℕ, ∃ hr : r < q + 1, x.obj ⟨r, hr⟩ = none := by
        by_contra h; apply hx; intro i
        cases ho : x.obj i with
        | none => exact absurd ⟨i.val, i.isLt, ho⟩ h
        | some _ => rfl
      let r := Nat.find hex_none
      obtain ⟨hr_lt, hxr⟩ := Nat.find_spec hex_none
      have hsome : ∀ (i : ℕ) (hi : i < r),
          ∃ m : ℕ, x.obj ⟨i, show i < q + 1 by omega⟩ = some m := by
        intro i hi
        cases ho : x.obj ⟨i, show i < q + 1 by omega⟩ with
        | none => exact absurd ⟨show i < q + 1 by omega, ho⟩ (Nat.find_min hex_none hi)
        | some m => exact ⟨m, rfl⟩
      have hnone : ∀ (i : ℕ) (hi : r ≤ i) (hiq : i < q + 1), x.obj ⟨i, hiq⟩ = none := by
        intro i hi hiq
        cases ho : x.obj ⟨i, hiq⟩ with
        | none => rfl
        | some m =>
          have f := (x.map (homOfLE (show (⟨r, hr_lt⟩ : Fin (q + 1)) ≤ ⟨i, hiq⟩ from hi))).valid
          have hmv : ∀ {ox oy : M2} {b : Bool}, m2Valid ox oy b → ox = none → oy = some m → False :=
            by rintro _ _ _ hv rfl rfl; exact hv
          exact False.elim (hmv f hxr ho)
      let v : Fin r → ℕ := fun i => Classical.choose (hsome i.val i.isLt)
      have hv_spec : ∀ i : Fin r,
          x.obj ⟨i.val, show i.val < q + 1 by have := i.isLt; omega⟩ = some (v i) :=
        fun i => Classical.choose_spec (hsome i.val i.isLt)
      have hv_adj : ∀ (i : ℕ) (hi : i + 1 < r), v ⟨i, by omega⟩ < v ⟨i + 1, hi⟩ := by
        intro i hi
        let fi : Fin q := ⟨i, by omega⟩
        have hf := (x.map (homOfLE (Fin.castSucc_le_succ fi))).valid
        have h1 : x.obj fi.castSucc = some (v ⟨i, by omega⟩) := hv_spec ⟨i, by omega⟩
        have h2 : x.obj fi.succ = some (v ⟨i + 1, hi⟩) := hv_spec ⟨i + 1, hi⟩
        have hvalid : ∀ {ox oy : M2} {b : Bool}, m2Valid ox oy b →
            ∀ {mx my : ℕ}, ox = some mx → oy = some my → mx < my ∨ (mx = my ∧ b = false) := by
          rintro _ _ _ hv _ _ rfl rfl; exact hv
        rcases hvalid hf h1 h2 with hlt | ⟨he, hb⟩
        · exact hlt
        · exact absurd ⟨fi, h1.trans (he ▸ h2.symm), hb⟩ hdeg
      have hv_sm : StrictMono v := by
        intro a b hab
        have hlt : a.val < b.val := hab
        have hgen : ∀ (k : ℕ) (hk : a.val + k + 1 < r),
            v a < v ⟨a.val + k + 1, hk⟩ := by
          intro k; induction k with
          | zero => intro hk; exact hv_adj a.val hk
          | succ k ih =>
            intro hk; exact Nat.lt_trans (ih (by omega)) (hv_adj (a.val + k + 1) hk)
        have hbk : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
        have h0 := hgen (b.val - a.val - 1) (by have := b.isLt; omega)
        have hfe : (⟨a.val + (b.val - a.val - 1) + 1, by have := b.isLt; omega⟩ : Fin r) = b :=
          Fin.ext hbk
        rwa [hfe] at h0
      let rFin : Fin (q + 1) := ⟨r, hr_lt⟩
      let e : Fin r → Bool := fun i =>
        (x.map (homOfLE (show (⟨i.val, show i.val < q + 1 by have := i.isLt; omega⟩ : Fin (q + 1)) ≤
          rFin from Nat.le_of_lt i.isLt))).bit
      let c : M2Code := { r := r, v := v, hv := hv_sm, e := e, s := q - r }
      have hdim : c.dim = q := by dsimp [M2Code.dim, c]; omega
      have htail : ∀ (k : ℕ) (hk : r + k < q + 1),
          (x.map (homOfLE (show rFin ≤ ⟨r + k, hk⟩ from Nat.le_add_right r k))).bit =
            (k % 2 == 1) := by
        intro k; induction k with
        | zero =>
          intro hk
          change (x.map (𝟙 rFin)).bit = false; rw [x.map_id]; rfl
        | succ k ih =>
          intro hk
          let fk : Fin q := ⟨r + k, by omega⟩
          have hadj_true : (x.map (homOfLE (Fin.castSucc_le_succ fk))).bit = true := by
            cases hb : (x.map (homOfLE (Fin.castSucc_le_succ fk))).bit with
            | true => rfl
            | false =>
              exfalso; apply hdeg
              exact ⟨fk, (hnone (r + k) (by omega) (show r + k < q + 1 by omega)).trans
                (hnone (r + k + 1) (by omega) hk).symm, hb⟩
          have hcomp : x.map (homOfLE (show rFin ≤ fk.castSucc from Nat.le_add_right r k)) ≫
              x.map (homOfLE (Fin.castSucc_le_succ fk)) =
              x.map (homOfLE (show rFin ≤ ⟨r + (k + 1), hk⟩ from Nat.le_add_right r _)) := by
            rw [← x.map_comp]; rfl
          have hcb := congrArg M2Hom.bit hcomp
          change z2Add _ _ = _ at hcb
          rw [← hcb, ih (by omega), hadj_true]
          rcases Nat.mod_two_eq_zero_or_one k with hm | hm
          · have hm2 : (k + 1) % 2 = 1 := by omega
            rw [hm, hm2]; rfl
          · have hm2 : (k + 1) % 2 = 0 := by omega
            rw [hm, hm2]; rfl
      have hbit_r : ∀ (i : Fin (q + 1)),
          c.vbit ⟨i.val, by have : i.val < q + 1 := i.isLt; omega⟩ =
            if h : i.val ≤ r then (x.map (homOfLE (show i ≤ rFin from h))).bit
            else (x.map (homOfLE (show rFin ≤ i from Fin.le_def.mpr (by dsimp [rFin]; omega)))).bit :=
        fun i => by
          dsimp only [M2Code.vbit, c]
          by_cases hi : i.val < r
          · rw [dif_pos hi, dif_pos (Nat.le_of_lt hi)]
          · rw [dif_neg hi]
            by_cases he : i.val = r
            · rw [dif_pos (Nat.le_of_eq he)]
              have hz : (i.val - r) % 2 = 0 := by omega
              rw [hz]
              have hif : i = rFin := Fin.ext he
              have : ∀ (u : Fin (q + 1)), u = rFin → ∀ (hu : u ≤ rFin),
                  (x.map (homOfLE hu)).bit = false := by
                rintro _ rfl _; change (x.map (𝟙 rFin)).bit = false; rw [x.map_id]; rfl
              exact (this i hif _).symm
            · rw [dif_neg (by omega)]
              have hk := htail (i.val - r) (show r + (i.val - r) < q + 1 by
                have : i.val < q + 1 := i.isLt; omega)
              have hfe : (⟨r + (i.val - r), show r + (i.val - r) < q + 1 by
                have : i.val < q + 1 := i.isLt; omega⟩ : Fin (q + 1)) = i :=
                Fin.ext (show r + (i.val - r) = i.val by omega)
              have : ∀ (u : Fin (q + 1)) (hu1 : rFin ≤ u), u = i →
                  ∀ (hu2 : rFin ≤ i), (x.map (homOfLE hu1)).bit = (x.map (homOfLE hu2)).bit := by
                rintro _ _ rfl _; rfl
              exact ((this _ _ hfe _).symm.trans hk).symm
      let iso : ⦋q⦌ ⟶ ⦋c.dim⦌ := SimplexCategory.Hom.mk
        ⟨fun i => ⟨i.val, show i.val < c.dim + 1 by have : i.val < q + 1 := i.isLt; omega⟩,
          fun _ _ h => h⟩
      refine ⟨c, iso, fun j => ⟨⟨j.val, show j.val < q + 1 by
        have : j.val < c.dim + 1 := j.isLt; omega⟩, Fin.ext rfl⟩, ?_⟩
      refine nerveM2_ext (fun i => ?_) (fun a b hab => ?_)
      · change c.vobj ⟨i.val, _⟩ = x.obj i
        dsimp only [M2Code.vobj, c]
        by_cases hi : i.val < r
        · rw [dif_pos hi]; exact (hv_spec ⟨i.val, hi⟩).symm
        · rw [dif_neg hi]; exact (hnone i.val (by omega) i.isLt).symm
      · change z2Add (c.vbit ⟨a.val, _⟩) (c.vbit ⟨b.val, _⟩) = (x.map (homOfLE hab)).bit
        rw [hbit_r a, hbit_r b]
        have hav : a.val ≤ b.val := hab
        by_cases hb_le : b.val ≤ r
        · have ha_le : a.val ≤ r := by omega
          rw [dif_pos ha_le, dif_pos hb_le]
          have hc' : x.map (homOfLE hab) ≫ x.map (homOfLE (show b ≤ rFin from hb_le)) =
              x.map (homOfLE (show a ≤ rFin from ha_le)) := by rw [← x.map_comp]; rfl
          have hcb := congrArg M2Hom.bit hc'
          change z2Add _ _ = _ at hcb
          rw [← hcb, z2Add_assoc, z2Add_self, z2Add_false]
        · by_cases ha_le : a.val ≤ r
          · rw [dif_pos ha_le, dif_neg hb_le]
            have hc' : x.map (homOfLE (show a ≤ rFin from ha_le)) ≫
                x.map (homOfLE (show rFin ≤ b by change r ≤ b.val; omega)) =
                x.map (homOfLE hab) := by rw [← x.map_comp]; rfl
            exact congrArg M2Hom.bit hc'
          · rw [dif_neg ha_le, dif_neg hb_le]
            have hc' : x.map (homOfLE (show rFin ≤ a by change r ≤ a.val; omega)) ≫
                x.map (homOfLE hab) =
                x.map (homOfLE (show rFin ≤ b by change r ≤ b.val; omega)) := by
              rw [← x.map_comp]; rfl
            have hcb := congrArg M2Hom.bit hc'
            change z2Add _ _ = _ at hcb
            rw [← hcb, ← z2Add_assoc, z2Add_self, false_z2Add]

lemma m2Code_i_le_v (c : M2Code) (i : Fin c.r) : i.val ≤ c.v i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
      (c.hv (Fin.lt_def.mpr (Nat.lt_succ_self k))))

noncomputable def M2Code.pref (c : M2Code) : ℕ :=
  Nat.find (show ∃ p : ℕ, p = c.r ∨ ∃ hp : p < c.r, ¬ (c.v ⟨p, hp⟩ = p ∧ c.e ⟨p, hp⟩ = true)
    from ⟨c.r, Or.inl rfl⟩)

lemma m2Code_pref_le (c : M2Code) : c.pref ≤ c.r :=
  Nat.find_min' _ (Or.inl rfl)

lemma m2Code_lt_pref (c : M2Code) {i : ℕ} (hi : i < c.pref) :
    c.v ⟨i, lt_of_lt_of_le hi (m2Code_pref_le c)⟩ = i ∧
    c.e ⟨i, lt_of_lt_of_le hi (m2Code_pref_le c)⟩ = true := by
  by_contra h
  exact Nat.find_min (p := fun p => p = c.r ∨
    ∃ hp : p < c.r, ¬ (c.v ⟨p, hp⟩ = p ∧ c.e ⟨p, hp⟩ = true)) _ hi
    (Or.inr ⟨lt_of_lt_of_le hi (m2Code_pref_le c), h⟩)

lemma m2Code_at_pref (c : M2Code) (hp : c.pref < c.r) :
    ¬ (c.v ⟨c.pref, hp⟩ = c.pref ∧ c.e ⟨c.pref, hp⟩ = true) := by
  rcases Nat.find_spec (show ∃ p : ℕ, p = c.r ∨
      ∃ hp : p < c.r, ¬ (c.v ⟨p, hp⟩ = p ∧ c.e ⟨p, hp⟩ = true) from ⟨c.r, Or.inl rfl⟩) with
    he | ⟨_, h⟩
  · exact absurd he (Nat.ne_of_lt hp)
  · exact h

lemma m2Code_pref_eq (c : M2Code) (p : ℕ) (hple : p ≤ c.r)
    (hlt : ∀ (i : ℕ) (hi : i < p), c.v ⟨i, by omega⟩ = i ∧ c.e ⟨i, by omega⟩ = true)
    (hat : ∀ hp : p < c.r, ¬ (c.v ⟨p, hp⟩ = p ∧ c.e ⟨p, hp⟩ = true)) :
    c.pref = p := by
  apply le_antisymm
  · apply Nat.find_min'
    rcases Nat.eq_or_lt_of_le hple with rfl | hp
    · exact Or.inl rfl
    · exact Or.inr ⟨hp, hat hp⟩
  · by_contra h; have hcp : c.pref < p := by omega
    exact m2Code_at_pref c (by omega) (hlt c.pref hcp)

def M2Code.IsOpen (c : M2Code) : Prop :=
  ∀ hp : c.pref < c.r, c.pref < c.v ⟨c.pref, hp⟩

lemma m2Code_not_isOpen_iff (c : M2Code) :
    ¬ c.IsOpen ↔ ∃ hp : c.pref < c.r, c.v ⟨c.pref, hp⟩ = c.pref ∧ c.e ⟨c.pref, hp⟩ = false := by
  constructor
  · intro h; unfold M2Code.IsOpen at h; push Not at h
    obtain ⟨hp, hle⟩ := h
    have hve : c.v ⟨c.pref, hp⟩ = c.pref :=
      le_antisymm hle (m2Code_i_le_v c ⟨c.pref, hp⟩)
    have hat := m2Code_at_pref c hp
    cases he : c.e ⟨c.pref, hp⟩ with
    | false => exact ⟨hp, hve, he⟩
    | true => exact absurd ⟨hve, he⟩ hat
  · rintro ⟨hp, hve, _⟩ ho; exact Nat.ne_of_lt (ho hp) hve.symm

lemma m2_fin_lt {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a < b) :
    (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ := h

lemma m2_fin_le {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≤ b) :
    (⟨a, ha⟩ : Fin n) ≤ ⟨b, hb⟩ := h

def m2AtPred {α : Type} {r : ℕ} (f : Fin r → α) (dflt : α) (k : ℕ) : α :=
  if h : k - 1 < r then f ⟨k - 1, h⟩ else dflt

lemma m2AtPred_eq {α : Type} {r : ℕ} (f : Fin r → α) (dflt : α) {k : ℕ} (h : k - 1 < r) :
    m2AtPred f dflt k = f ⟨k - 1, h⟩ := dif_pos h

noncomputable def m2Filler (c : M2Code) (hc : c.IsOpen) : M2Code where
  r := c.r + 1
  v i :=
    if i.val < c.pref then i.val
    else if i.val = c.pref then c.pref
    else m2AtPred c.v 0 i.val
  hv := by
    intro a b hab
    have hlt : a.val < b.val := hab
    have hp := m2Code_pref_le c
    dsimp only
    by_cases ha1 : a.val < c.pref
    · rw [if_pos ha1]
      by_cases hb1 : b.val < c.pref
      · rw [if_pos hb1]; exact hlt
      · rw [if_neg hb1]
        by_cases hb2 : b.val = c.pref
        · rw [if_pos hb2]; omega
        · rw [if_neg hb2, m2AtPred_eq _ _ (by have : b.val < c.r + 1 := b.isLt; omega)]
          have := m2Code_i_le_v c ⟨b.val - 1, show b.val - 1 < c.r by
            have : b.val < c.r + 1 := b.isLt; omega⟩
          dsimp at this; omega
    · rw [if_neg ha1]
      have hb1 : ¬ b.val < c.pref := by omega
      have hb2 : b.val ≠ c.pref := by omega
      rw [if_neg hb1, if_neg hb2, m2AtPred_eq _ _ (by have : b.val < c.r + 1 := b.isLt; omega)]
      by_cases ha2 : a.val = c.pref
      · rw [if_pos ha2]
        have hbm : b.val - 1 < c.r := by have : b.val < c.r + 1 := b.isLt; omega
        have hpr : c.pref < c.r := by omega
        change c.pref < m2AtPred c.v 0 b.val; rw [m2AtPred_eq _ _ hbm]
        exact lt_of_lt_of_le (hc hpr)
          (c.hv.monotone (show (⟨c.pref, hpr⟩ : Fin c.r) ≤ ⟨b.val - 1, hbm⟩ by
            change c.pref ≤ b.val - 1; omega))
      · rw [if_neg ha2, m2AtPred_eq _ _ (by have : a.val < c.r + 1 := a.isLt; omega)]
        exact c.hv (m2_fin_lt (by omega))
  e i :=
    if i.val < c.pref then true
    else if i.val = c.pref then false
    else m2AtPred c.e false i.val
  s := c.s

lemma m2Filler_pref {c : M2Code} (hc : c.IsOpen) : (m2Filler c hc).pref = c.pref := by
  have hp := m2Code_pref_le c
  refine m2Code_pref_eq _ c.pref (by dsimp [m2Filler]; omega) (fun i hi => ?_) (fun _ => ?_)
  · change (if i < c.pref then _ else _) = i ∧ (if i < c.pref then _ else _) = true
    rw [if_pos hi, if_pos hi]; exact ⟨rfl, rfl⟩
  · dsimp [m2Filler]; simp

lemma m2Filler_not_isOpen {c : M2Code} (hc : c.IsOpen) : ¬ (m2Filler c hc).IsOpen := by
  rw [m2Code_not_isOpen_iff]
  have hp := m2Code_pref_le c
  have hpe := m2Filler_pref hc
  refine ⟨by change (m2Filler c hc).pref < c.r + 1; omega, ?_, ?_⟩
  · change (if (m2Filler c hc).pref < c.pref then _ else if (m2Filler c hc).pref = c.pref then _
      else _) = (m2Filler c hc).pref
    simp [hpe]
  · change (if (m2Filler c hc).pref < c.pref then _ else if (m2Filler c hc).pref = c.pref then _
      else _) = false
    simp [hpe]

def m2SkipFin {n : ℕ} (j : Fin n) (i : Fin (n - 1)) : Fin n :=
  if i.val < j.val then ⟨i.val, by have := j.isLt; omega⟩
  else ⟨i.val + 1, by have := i.isLt; omega⟩

lemma m2SkipFin_eq_succAbove {r : ℕ} (j : Fin (r + 1)) (i : Fin r) :
    m2SkipFin j i = j.succAbove i := by
  apply Fin.ext; dsimp [m2SkipFin]; split_ifs with h
  · exact (congrArg Fin.val (Fin.succAbove_of_castSucc_lt j i (m2_fin_lt h))).symm
  · exact (congrArg Fin.val (Fin.succAbove_of_le_castSucc j i
      (m2_fin_le (Nat.le_of_not_lt h)))).symm

def m2Drop (d : M2Code) (j : Fin d.r) : M2Code where
  r := d.r - 1
  v i := d.v (m2SkipFin j i)
  hv a b hab := by
    have hlt : a.val < b.val := hab
    apply d.hv; change (m2SkipFin j a).val < (m2SkipFin j b).val
    unfold m2SkipFin
    by_cases h1 : a.val < j.val <;> by_cases h2 : b.val < j.val
    · rw [if_pos h1, if_pos h2]; exact hlt
    · rw [if_pos h1, if_neg h2]; exact Nat.lt_succ_of_lt hlt
    · omega
    · rw [if_neg h1, if_neg h2]; exact Nat.succ_lt_succ hlt
  e i := d.e (m2SkipFin j i)
  s := d.s

lemma m2_succAbove_lt {r j i : ℕ} (hj : j < r + 1) (hi : i < r) (hlt : i < j) :
    (⟨j, hj⟩ : Fin (r + 1)).succAbove ⟨i, hi⟩ = ⟨i, by omega⟩ :=
  Fin.succAbove_of_castSucc_lt _ _ (m2_fin_lt hlt)

lemma m2_succAbove_ge {r j i : ℕ} (hj : j < r + 1) (hi : i < r) (hge : j ≤ i) :
    (⟨j, hj⟩ : Fin (r + 1)).succAbove ⟨i, hi⟩ = ⟨i + 1, by omega⟩ :=
  Fin.succAbove_of_le_castSucc _ _ (m2_fin_le hge)

lemma m2_succAbove_val_lt {r : ℕ} (j : Fin (r + 1)) (i : Fin r) (hlt : i.val < j.val) :
    (j.succAbove i).val = i.val := by
  rw [Fin.succAbove_of_castSucc_lt j i (Fin.lt_def.mpr hlt)]; rfl

lemma m2_succAbove_val_ge {r : ℕ} (j : Fin (r + 1)) (i : Fin r) (hge : j.val ≤ i.val) :
    (j.succAbove i).val = i.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc j i (Fin.le_def.mpr hge)]; rfl

lemma m2_unfill (d : M2Code) (hd : ¬ d.IsOpen) :
    ∃ (c : M2Code) (hc : c.IsOpen), m2Filler c hc = d ∧ c.r + 1 = d.r ∧ c.s = d.s := by
  obtain ⟨hp, hvp, hep⟩ := (m2Code_not_isOpen_iff d).mp hd
  let c := m2Drop d ⟨d.pref, hp⟩
  have hcr : c.r + 1 = d.r := by dsimp [c, m2Drop]; omega
  have hdrop_lt : ∀ (i : ℕ) (hi : i < d.pref),
      c.v ⟨i, by omega⟩ = d.v ⟨i, by omega⟩ ∧ c.e ⟨i, by omega⟩ = d.e ⟨i, by omega⟩ := fun i hi => by
    have hv : m2SkipFin (⟨d.pref, hp⟩ : Fin d.r) ⟨i, show i < d.r - 1 by omega⟩ =
        ⟨i, show i < d.r by omega⟩ := Fin.ext (by dsimp [m2SkipFin]; rw [if_pos hi])
    exact ⟨congrArg d.v hv, congrArg d.e hv⟩
  have hdrop_ge : ∀ (i : ℕ) (hi : d.pref ≤ i) (hir : i < d.r - 1),
      c.v ⟨i, hir⟩ = d.v ⟨i + 1, by omega⟩ ∧ c.e ⟨i, hir⟩ = d.e ⟨i + 1, by omega⟩ :=
    fun i hi hir => by
      have hv : m2SkipFin (⟨d.pref, hp⟩ : Fin d.r) ⟨i, hir⟩ =
          ⟨i + 1, show i + 1 < d.r by omega⟩ :=
        Fin.ext (by dsimp [m2SkipFin]; rw [if_neg (by omega)])
      exact ⟨congrArg d.v hv, congrArg d.e hv⟩
  have hcp : c.pref = d.pref := by
    refine m2Code_pref_eq c d.pref (by omega) (fun i hi => ?_) (fun hpc => ?_)
    · rw [(hdrop_lt i hi).1, (hdrop_lt i hi).2]; exact m2Code_lt_pref d hi
    · rw [(hdrop_ge d.pref (le_refl _) hpc).1]
      have hgt : d.pref < d.v ⟨d.pref + 1, by omega⟩ := by
        have := d.hv (show (⟨d.pref, hp⟩ : Fin d.r) < ⟨d.pref + 1, by omega⟩ from
          Nat.lt_succ_self d.pref)
        omega
      exact fun ⟨he, _⟩ => Nat.ne_of_lt hgt he.symm
  have hc : c.IsOpen := fun hpc => by
    rw [(hdrop_ge c.pref (by omega) hpc).1]
    have hgt : d.pref < d.v ⟨c.pref + 1, by omega⟩ := by
      have h1 : d.v ⟨c.pref + 1, by omega⟩ = d.v ⟨d.pref + 1, by omega⟩ :=
        congrArg d.v (Fin.ext (by dsimp; omega))
      have h2 := d.hv (show (⟨d.pref, hp⟩ : Fin d.r) < ⟨d.pref + 1, by omega⟩ from
        Nat.lt_succ_self d.pref)
      omega
    omega
  refine ⟨c, hc, m2Code_ext hcr rfl (fun i hi => ?_) (fun i hi => ?_), hcr, rfl⟩
  · change (if i < c.pref then _ else if i = c.pref then _ else _) = d.v ⟨i, _⟩
    by_cases h1 : i < d.pref
    · rw [if_pos (show i < c.pref by omega)]; exact (m2Code_lt_pref d h1).1.symm
    · rw [if_neg (show ¬ i < c.pref by omega)]
      by_cases h2 : i = d.pref
      · rw [if_pos (show i = c.pref by omega), hcp]; subst h2; exact hvp.symm
      · have hid : i < d.r := by change i < c.r + 1 at hi; omega
        rw [if_neg (show i ≠ c.pref by omega), m2AtPred_eq _ _ (by omega)]
        refine ((hdrop_ge (i - 1) (by omega) (by omega)).1).trans ?_
        exact congrArg d.v (Fin.ext (show i - 1 + 1 = i by omega))
  · change (if i < c.pref then _ else if i = c.pref then _ else _) = d.e ⟨i, _⟩
    by_cases h1 : i < d.pref
    · rw [if_pos (show i < c.pref by omega)]; exact (m2Code_lt_pref d h1).2.symm
    · rw [if_neg (show ¬ i < c.pref by omega)]
      by_cases h2 : i = d.pref
      · rw [if_pos (show i = c.pref by omega)]; subst h2; exact hep.symm
      · have hid : i < d.r := by change i < c.r + 1 at hi; omega
        rw [if_neg (show i ≠ c.pref by omega), m2AtPred_eq _ _ (by omega)]
        refine ((hdrop_ge (i - 1) (by omega) (by omega)).2).trans ?_
        exact congrArg d.e (Fin.ext (show i - 1 + 1 = i by omega))

def M2Code.wt (c : M2Code) : ℕ :=
  (Finset.univ.filter fun i : Fin c.r => c.e i = true).card

lemma m2Filler_dim {c : M2Code} (hc : c.IsOpen) : (m2Filler c hc).dim = c.dim + 1 :=
  Nat.succ_add c.r c.s

noncomputable def m2OpenFace {c : M2Code} (_ : c.IsOpen) : Fin (c.dim + 2) :=
  ⟨c.pref, by have := m2Code_pref_le c; dsimp [M2Code.dim]; omega⟩

lemma m2OpenFace_lt {c : M2Code} (hc : c.IsOpen) : (m2OpenFace hc).val < c.dim + 1 := by
  have := m2Code_pref_le c; dsimp [m2OpenFace, M2Code.dim]; omega

def m2CastHom {d₁ d₂ : ℕ} (h : d₁ = d₂) : ⦋d₂⦌ ⟶ ⦋d₁⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i => ⟨i.val, show i.val < d₁ + 1 by have : i.val < d₂ + 1 := i.isLt; omega⟩
      monotone' := fun _ _ hle => hle }

def m2CastSimplex {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : (nerve M2) _⦋d₁⦌) : (nerve M2) _⦋d₂⦌ :=
  (nerve M2).map (m2CastHom h).op x

lemma m2CastSimplex_rfl {d : ℕ} (x : (nerve M2) _⦋d⦌) : m2CastSimplex rfl x = x := by
  have : m2CastHom (rfl : d = d) = 𝟙 ⦋d⦌ := rfl
  unfold m2CastSimplex; rw [this, op_id, (nerve M2).map_id]; rfl

lemma m2CastSimplex_isNonDeg {d₁ d₂ : ℕ} (h : d₁ = d₂) {x : (nerve M2) _⦋d₁⦌}
    (hx : IsNonDeg x) : IsNonDeg (m2CastSimplex h x) := by
  subst h; rwa [m2CastSimplex_rfl]

noncomputable def m2Tau {c : M2Code} (hc : c.IsOpen) : (nerve M2) _⦋c.dim + 1⦌ :=
  m2CastSimplex (m2Filler_dim hc) (m2Filler c hc).simplex

lemma m2Tau_δ_open {c : M2Code} (hc : c.IsOpen) :
    (nerve M2).δ (m2OpenFace hc) (m2Tau hc) = c.simplex := by
  have hp := m2Code_pref_le c
  have hobj_eq : ∀ i : Fin (c.dim + 1),
      (m2Filler c hc).vobj ⟨((m2OpenFace hc).succAbove i).val,
        by have := ((m2OpenFace hc).succAbove i).isLt; dsimp [m2Filler, M2Code.dim]; omega⟩ =
        c.vobj i := fun i => by
    by_cases hi : i.val < c.pref
    · have hsa : ((m2OpenFace hc).succAbove i).val = i.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [m2OpenFace]; exact hi))]; rfl
      simp only [hsa, M2Code.vobj, m2Filler]
      rw [dif_pos (show i.val < c.r + 1 by omega), if_pos hi, dif_pos (by omega)]
      exact congrArg some (m2Code_lt_pref c hi).1.symm
    · have hsa : ((m2OpenFace hc).succAbove i).val = i.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [m2OpenFace]; omega))]
        rfl
      simp only [hsa, M2Code.vobj, m2Filler]
      by_cases hir : i.val < c.r
      · rw [dif_pos (Nat.succ_lt_succ hir), if_neg (by omega), if_neg (by omega),
          m2AtPred_eq _ _ hir, dif_pos hir]
        exact congrArg (fun z => some (c.v z)) (Fin.ext (Nat.add_sub_cancel i.val 1))
      · rw [dif_neg (by omega), dif_neg hir]
  have hbit_eq : ∀ i : Fin (c.dim + 1),
      (m2Filler c hc).vbit ⟨((m2OpenFace hc).succAbove i).val,
        by have := ((m2OpenFace hc).succAbove i).isLt; dsimp [m2Filler, M2Code.dim]; omega⟩ =
        c.vbit i := fun i => by
    by_cases hi : i.val < c.pref
    · have hsa : ((m2OpenFace hc).succAbove i).val = i.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [m2OpenFace]; exact hi))]; rfl
      simp only [hsa, M2Code.vbit, m2Filler]
      rw [dif_pos (show i.val < c.r + 1 by omega), if_pos hi, dif_pos (by omega)]
      exact (m2Code_lt_pref c hi).2.symm
    · have hsa : ((m2OpenFace hc).succAbove i).val = i.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [m2OpenFace]; omega))]
        rfl
      simp only [hsa, M2Code.vbit, m2Filler]
      by_cases hir : i.val < c.r
      · rw [dif_pos (Nat.succ_lt_succ hir), if_neg (by omega), if_neg (by omega),
          m2AtPred_eq _ _ hir, dif_pos hir]
        exact congrArg c.e (Fin.ext (Nat.add_sub_cancel i.val 1))
      · rw [dif_neg (by omega), dif_neg hir]
        have : i.val + 1 - (c.r + 1) = i.val - c.r := by omega
        rw [this]
  refine nerveM2_ext (fun i => hobj_eq i) fun a b _ => ?_
  exact congrArg₂ z2Add (hbit_eq a) (hbit_eq b)

/-- The 3-Nat lexicographic strict order `(s, r, wt)` on `M2Code`. -/
def m2Lt (a b : M2Code) : Prop :=
  a.s < b.s ∨ (a.s = b.s ∧ (a.r < b.r ∨ (a.r = b.r ∧ a.wt < b.wt)))

lemma m2Lt_irrefl (a : M2Code) : ¬ m2Lt a a := by unfold m2Lt; omega

lemma m2Lt_trans {a b c : M2Code} (h1 : m2Lt a b) (h2 : m2Lt b c) : m2Lt a c := by
  unfold m2Lt at *; omega

lemma m2Lt_wf : WellFounded m2Lt := by
  have hacc : ∀ s : ℕ, ∀ r : ℕ, ∀ w : ℕ, ∀ c : M2Code,
      c.s = s → c.r = r → c.wt = w → Acc m2Lt c := by
    intro s; induction s using Nat.strongRecOn with | ind s ihs =>
    intro r; induction r using Nat.strongRecOn with | ind r ihr =>
    intro w; induction w using Nat.strongRecOn with | ind w ihw =>
    intro c hs hr hw; refine Acc.intro c fun d hd => ?_
    rcases hd with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
    · exact ihs d.s (hs ▸ h1) d.r d.wt d rfl rfl rfl
    · exact ihr d.r (hr ▸ h2) d.wt d (e1.trans hs) rfl rfl
    · exact ihw d.wt (hw ▸ h3) d (e1.trans hs) (e2.trans hr) rfl
  exact ⟨fun c => hacc c.s c.r c.wt c rfl rfl rfl⟩

abbrev M2Open : Type := { c : M2Code // c.IsOpen }

noncomputable def m2SubOf (S : Set M2Open) : (nerve M2).Subcomplex :=
  nerveC2Sub ⊔ ⨆ x : S, Subcomplex.ofSimplex (m2Tau x.1.2)

lemma m2Code_mem_of_lt (d : M2Code) {c : M2Code} (hlt : m2Lt d c)
    {n : SimplexCategory} (α : n ⟶ ⦋d.dim⦌) {S : Set M2Open}
    (hlow : ∀ y : M2Open, m2Lt y.1 c → y ∈ S) :
    (nerve M2).map α.op d.simplex ∈ (m2SubOf S).obj (Opposite.op n) := by
  right; rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  by_cases hd : d.IsOpen
  · refine ⟨⟨⟨d, hd⟩, hlow ⟨d, hd⟩ hlt⟩, ?_⟩
    rw [← m2Tau_δ_open hd]
    exact (Subcomplex.ofSimplex (m2Tau hd)).map α.op
      ((Subcomplex.ofSimplex (m2Tau hd)).map (SimplexCategory.δ _).op
        (Subcomplex.mem_ofSimplex_obj _))
  · obtain ⟨c', hc', hfe, hcr, hcs⟩ := m2_unfill d hd
    have hlt' : m2Lt c' c := m2Lt_trans (Or.inr ⟨hcs, Or.inl (by omega)⟩) hlt
    refine ⟨⟨⟨c', hc'⟩, hlow ⟨c', hc'⟩ hlt'⟩, ?_⟩
    have hdim : c'.dim + 1 = d.dim := by rw [← hfe]; exact (m2Filler_dim hc').symm
    have hdeq : d.simplex = m2CastSimplex hdim (m2Tau hc') := by
      subst hfe; exact nerveM2_ext (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hdeq]
    exact (Subcomplex.ofSimplex (m2Tau hc')).map α.op
      ((Subcomplex.ofSimplex (m2Tau hc')).map (m2CastHom hdim).op
        (Subcomplex.mem_ofSimplex_obj (m2Tau hc')))

lemma m2Drop_filler_face {c : M2Code} (hc : c.IsOpen) (j : Fin (c.r + 1)) :
    (nerve M2).δ ⟨j.val, by dsimp [M2Code.dim]; have := j.isLt; omega⟩ (m2Tau hc) =
      m2CastSimplex (show (m2Drop (m2Filler c hc) j).dim = c.dim from rfl)
        (m2Drop (m2Filler c hc) j).simplex := by
  let jf : Fin (c.dim + 2) := ⟨j.val, by dsimp [M2Code.dim]; have := j.isLt; omega⟩
  have hobj_eq : ∀ i : Fin (c.dim + 1),
      (m2Filler c hc).vobj ⟨(jf.succAbove i).val,
        by have := (jf.succAbove i).isLt; dsimp [m2Filler, M2Code.dim]; omega⟩ =
      (m2Drop (m2Filler c hc) j).vobj i := fun i => by
    by_cases hir : i.val < c.r
    · have h1 : (jf.succAbove i).val = (j.succAbove ⟨i.val, hir⟩).val := by
        by_cases hij : i.val < j.val
        · rw [m2_succAbove_val_lt jf i hij, m2_succAbove_val_lt j ⟨i.val, hir⟩ hij]
        · have hge : j.val ≤ i.val := Nat.le_of_not_lt hij
          rw [m2_succAbove_val_ge jf i hge, m2_succAbove_val_ge j ⟨i.val, hir⟩ hge]
      have hlt1 : (jf.succAbove i).val < c.r + 1 := by
        rw [h1]; exact (j.succAbove ⟨i.val, hir⟩).isLt
      change (m2Filler c hc).vobj ⟨(jf.succAbove i).val, _⟩ = (m2Drop (m2Filler c hc) j).vobj i
      unfold M2Code.vobj
      rw [dif_pos (show (jf.succAbove i).val < (m2Filler c hc).r from hlt1),
        dif_pos (show i.val < (m2Drop (m2Filler c hc) j).r from hir)]
      exact congrArg (fun k => some ((m2Filler c hc).v k)) (Fin.ext h1)
    · have hge : j.val ≤ i.val := by have := j.isLt; omega
      have h1 : (jf.succAbove i).val = i.val + 1 := m2_succAbove_val_ge jf i hge
      unfold M2Code.vobj
      rw [dif_neg (show ¬ (jf.succAbove i).val < (m2Filler c hc).r by
        change ¬ _ < c.r + 1; omega),
        dif_neg (show ¬ i.val < (m2Drop (m2Filler c hc) j).r from hir)]
  have hbit_eq : ∀ i : Fin (c.dim + 1),
      (m2Filler c hc).vbit ⟨(jf.succAbove i).val,
        by have := (jf.succAbove i).isLt; dsimp [m2Filler, M2Code.dim]; omega⟩ =
      (m2Drop (m2Filler c hc) j).vbit i := fun i => by
    by_cases hir : i.val < c.r
    · have h1 : (jf.succAbove i).val = (j.succAbove ⟨i.val, hir⟩).val := by
        by_cases hij : i.val < j.val
        · rw [m2_succAbove_val_lt jf i hij, m2_succAbove_val_lt j ⟨i.val, hir⟩ hij]
        · have hge : j.val ≤ i.val := Nat.le_of_not_lt hij
          rw [m2_succAbove_val_ge jf i hge, m2_succAbove_val_ge j ⟨i.val, hir⟩ hge]
      have hlt1 : (jf.succAbove i).val < c.r + 1 := by
        rw [h1]; exact (j.succAbove ⟨i.val, hir⟩).isLt
      unfold M2Code.vbit
      rw [dif_pos (show (jf.succAbove i).val < (m2Filler c hc).r from hlt1),
        dif_pos (show i.val < (m2Drop (m2Filler c hc) j).r from hir)]
      exact congrArg (m2Filler c hc).e (Fin.ext h1)
    · have hge : j.val ≤ i.val := by have := j.isLt; omega
      have h1 : (jf.succAbove i).val = i.val + 1 := m2_succAbove_val_ge jf i hge
      unfold M2Code.vbit
      rw [dif_neg (show ¬ (jf.succAbove i).val < (m2Filler c hc).r by
        change ¬ _ < c.r + 1; omega),
        dif_neg (show ¬ i.val < (m2Drop (m2Filler c hc) j).r from hir)]
      have hsub : (jf.succAbove i).val - (m2Filler c hc).r =
          i.val - (m2Drop (m2Filler c hc) j).r := by
        change (jf.succAbove i).val - (c.r + 1) = i.val - c.r; omega
      rw [hsub]
  exact nerveM2_ext (fun i => hobj_eq i) fun a b _ => congrArg₂ z2Add (hbit_eq a) (hbit_eq b)

lemma m2Drop_wt_lt' {c : M2Code} (hc : c.IsOpen) {j : Fin (c.r + 1)} (hj : j.val < c.pref) :
    (m2Drop (m2Filler c hc) j).wt < c.wt := by
  have hp := m2Code_pref_le c
  let dec₁ : DecidablePred (fun i : Fin c.r => (m2Drop (m2Filler c hc) j).e i = true) :=
    fun i => instDecidableEqBool _ _
  let S₁ : Finset (Fin c.r) := @Finset.filter (Fin c.r) _ dec₁ Finset.univ
  let S₂ : Finset (Fin c.r) := Finset.univ.filter fun i : Fin c.r => c.e i = true
  have hsub : S₁ ⊆ S₂ := by
    intro i hi
    have hi' := (@Finset.mem_filter _ _ dec₁ Finset.univ i).mp hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have he : (m2Filler c hc).e (j.succAbove i) = true :=
      (congrArg (m2Filler c hc).e (m2SkipFin_eq_succAbove j i)).symm.trans hi'.2
    by_cases h1 : i.val < j.val
    · exact (m2Code_lt_pref c (by omega)).2
    · have hsa : (j.succAbove i).val = i.val + 1 :=
        m2_succAbove_val_ge j i (Nat.le_of_not_lt h1)
      change (if (j.succAbove i).val < c.pref then true
        else if (j.succAbove i).val = c.pref then false else _) = true at he
      by_cases h2 : i.val + 1 < c.pref
      · exact (m2Code_lt_pref c (by omega)).2
      · rw [if_neg (show ¬ (j.succAbove i).val < c.pref by omega)] at he
        by_cases h3 : i.val + 1 = c.pref
        · rw [if_pos (show (j.succAbove i).val = c.pref by omega)] at he
          exact absurd he Bool.false_ne_true
        · have hlt_r : (j.succAbove i).val - 1 < c.r := by have := i.isLt; omega
          rw [if_neg (show (j.succAbove i).val ≠ c.pref by omega), m2AtPred_eq _ _ hlt_r] at he
          exact (congrArg c.e (Fin.ext (show i.val = (j.succAbove i).val - 1 by omega))).trans he
  let pm1 : Fin c.r := ⟨c.pref - 1, by omega⟩
  have h2 : pm1 ∈ S₂ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (m2Code_lt_pref c (show c.pref - 1 < c.pref by omega)).2⟩
  have h1 : pm1 ∉ S₁ := fun hm => by
    have h0 := ((@Finset.mem_filter _ _ dec₁ Finset.univ pm1).mp hm).2
    have h : (m2Filler c hc).e (j.succAbove pm1) = true :=
      (congrArg (m2Filler c hc).e (m2SkipFin_eq_succAbove j pm1)).symm.trans h0
    have hsa : (j.succAbove pm1).val = c.pref :=
      (m2_succAbove_val_ge j pm1 (by dsimp [pm1]; omega)).trans (by dsimp [pm1]; omega)
    change (if (j.succAbove pm1).val < c.pref then true
      else if (j.succAbove pm1).val = c.pref then false else _) = true at h
    rw [if_neg (by omega), if_pos hsa] at h
    exact Bool.false_ne_true h
  change S₁.card < S₂.card
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun he => h1 (by rw [he]; exact h2)⟩)

lemma m2Drop_not_isOpen_of_gt {c : M2Code} (hc : c.IsOpen) {j : Fin (c.r + 1)}
    (hj : c.pref < j.val) : ¬ (m2Drop (m2Filler c hc) j).IsOpen := by
  have hp := m2Code_pref_le c
  have hpr : c.pref < c.r := by have := j.isLt; omega
  let d := m2Drop (m2Filler c hc) j
  have hd_lt : ∀ (i : ℕ) (hi : i < j.val) (hir : i < c.r),
      d.v ⟨i, hir⟩ = (m2Filler c hc).v ⟨i, Nat.lt_succ_of_lt hir⟩ ∧
      d.e ⟨i, hir⟩ = (m2Filler c hc).e ⟨i, Nat.lt_succ_of_lt hir⟩ := fun i hi hir => by
    have hv : j.succAbove ⟨i, hir⟩ = ⟨i, Nat.lt_succ_of_lt hir⟩ :=
      Fin.ext (m2_succAbove_val_lt j ⟨i, hir⟩ hi)
    exact ⟨congrArg (m2Filler c hc).v hv, congrArg (m2Filler c hc).e hv⟩
  have hdp : d.pref = c.pref := by
    refine m2Code_pref_eq d c.pref (Nat.le_of_lt hpr) (fun i hi => ?_) (fun _ => ?_)
    · rw [(hd_lt i (by omega) (by omega)).1, (hd_lt i (by omega) (by omega)).2]
      change (if i < c.pref then _ else _) = i ∧ (if i < c.pref then _ else _) = true
      rw [if_pos hi, if_pos hi]; exact ⟨rfl, rfl⟩
    · rw [(hd_lt c.pref hj hpr).2]
      dsimp [m2Filler]; rw [if_neg (lt_irrefl _), if_pos rfl]
      exact fun ⟨_, h⟩ => Bool.false_ne_true h
  rw [m2Code_not_isOpen_iff]
  have hdpr : d.pref < c.r := hdp ▸ hpr
  refine ⟨hdpr, ?_, ?_⟩
  · rw [(hd_lt d.pref (by omega) hdpr).1]
    change (if d.pref < c.pref then _ else if d.pref = c.pref then _ else _) = d.pref
    rw [if_neg (by omega), if_pos hdp, hdp]
  · rw [(hd_lt d.pref (by omega) hdpr).2]
    change (if d.pref < c.pref then _ else if d.pref = c.pref then _ else _) = false
    rw [if_neg (by omega), if_pos hdp]

/-- Every face `j ≠ m2OpenFace hc` of `m2Tau hc` lies in `m2SubOf S` for any lower set `S`
containing all opens of rank `< c`. -/
lemma m2Tau_faces_mem {c : M2Code} (hc : c.IsOpen) {S : Set M2Open}
    (hlow : ∀ y : M2Open, m2Lt y.1 c → y ∈ S)
    (j : Fin (c.dim + 2)) (hj : j ≠ m2OpenFace hc) :
    (nerve M2).δ j (m2Tau hc) ∈ (m2SubOf S).obj (Opposite.op ⦋c.dim⦌) := by
  have hjv : j.val ≠ c.pref := fun e => hj (Fin.ext e)
  by_cases hjr : j.val < c.r + 1
  · let jr : Fin (c.r + 1) := ⟨j.val, hjr⟩
    have hfe : (nerve M2).δ j (m2Tau hc) =
        m2CastSimplex rfl (m2Drop (m2Filler c hc) jr).simplex := m2Drop_filler_face hc jr
    rw [hfe, m2CastSimplex_rfl]
    let d := m2Drop (m2Filler c hc) jr
    by_cases hjp : j.val < c.pref
    · have hlt : m2Lt d c := Or.inr ⟨rfl, Or.inr ⟨rfl, m2Drop_wt_lt' hc hjp⟩⟩
      have hm := m2Code_mem_of_lt d hlt (𝟙 ⦋d.dim⦌) hlow
      rw [op_id, (nerve M2).map_id] at hm; exact hm
    · have hgt : c.pref < j.val := by omega
      have hno : ¬ d.IsOpen := m2Drop_not_isOpen_of_gt hc hgt
      obtain ⟨c', hc', hfe', hcr', hcs'⟩ := m2_unfill d hno
      have hlt' : m2Lt c' c :=
        Or.inr ⟨hcs', Or.inl (by change c'.r + 1 = c.r at hcr'; omega)⟩
      have hdim' : c'.dim + 1 = c.dim := by
        change c'.dim + 1 = d.dim; rw [← hfe']; exact (m2Filler_dim hc').symm
      have hdeq : d.simplex = m2CastSimplex hdim' (m2Tau hc') := by
        have hgen : ∀ (z : M2Code) (he : m2Filler c' hc' = z)
            (hd : c'.dim + 1 = z.dim), z.simplex = m2CastSimplex hd (m2Tau hc') := by
          rintro _ rfl _; exact nerveM2_ext (fun _ => rfl) (fun _ _ _ => rfl)
        exact hgen d hfe' hdim'
      have hmem' : d.simplex ∈ (Subcomplex.ofSimplex (m2Tau hc')).obj (Opposite.op ⦋c.dim⦌) := by
        rw [hdeq]; exact (Subcomplex.ofSimplex (m2Tau hc')).map (m2CastHom hdim').op
          (Subcomplex.mem_ofSimplex_obj (m2Tau hc'))
      right
      have hU : d.simplex ∈ (⨆ i : S, Subcomplex.ofSimplex (m2Tau i.1.2)).obj
          (Opposite.op ⦋c.dim⦌) := by
        rw [Subfunctor.iSup_obj]
        exact Set.mem_iUnion.mpr ⟨⟨⟨c', hc'⟩, hlow ⟨c', hc'⟩ hlt'⟩, hmem'⟩
      exact hU
  · cases hcs : c.s with
    | zero =>
      left; intro i
      have hjlast : j.val = c.r + 1 := by
        have : j.val < c.dim + 2 := j.isLt; dsimp [M2Code.dim] at this; omega
      have hilt : i.val < c.r + 1 := by
        have : i.val < c.dim + 1 := i.isLt; dsimp [M2Code.dim] at this; omega
      have hsa : (j.succAbove i).val = i.val := m2_succAbove_val_lt j i (by omega)
      change ((m2Filler c hc).vobj ⟨(j.succAbove i).val, _⟩).isSome = true
      unfold M2Code.vobj
      rw [dif_pos (show (j.succAbove i).val < (m2Filler c hc).r by change _ < c.r + 1; omega)]
      rfl
    | succ s' =>
      have hnot : (nerve M2).δ j (m2Tau hc) ∉ nerveC2Sub.obj (Opposite.op ⦋c.dim⦌) := by
        intro hmem
        have hl := hmem (Fin.last c.dim)
        change ((m2Filler c hc).vobj ⟨(j.succAbove (Fin.last c.dim)).val, _⟩).isSome = true at hl
        have hge : c.r + 1 ≤ (j.succAbove (Fin.last c.dim)).val := by
          by_cases h : (Fin.last c.dim).val < j.val
          · rw [m2_succAbove_val_lt j _ h, Fin.val_last]; dsimp [M2Code.dim]; omega
          · rw [m2_succAbove_val_ge j _ (Nat.le_of_not_lt h), Fin.val_last]
            dsimp [M2Code.dim]; omega
        unfold M2Code.vobj at hl
        rw [dif_neg (show ¬ (j.succAbove (Fin.last c.dim)).val < (m2Filler c hc).r by
          change ¬ _ < c.r + 1; omega)] at hl
        exact Bool.false_ne_true hl
      obtain ⟨d, α, hsurj, hfac⟩ := m2_factor c.dim ((nerve M2).δ j (m2Tau hc)) hnot
      have hds : d.s < c.s := by
        have hpre : ∀ k : Fin (d.s + 1), ∃ t : Fin (s' + 1),
            (α.toOrderHom ⟨c.r + 1 + t.val, show c.r + 1 + t.val < c.dim + 1 by
              dsimp [M2Code.dim]; omega⟩).val = d.r + k.val := by
          intro k
          obtain ⟨u, hu⟩ := hsurj ⟨d.r + k.val, show d.r + k.val < d.dim + 1 by
            dsimp [M2Code.dim]; omega⟩
          have hu_ge : c.r + 1 ≤ u.val := by
            by_contra hlt
            have h1 := congrArg (fun z => z.obj u) hfac
            change d.vobj (α.toOrderHom u) =
              (m2Filler c hc).vobj ⟨(j.succAbove u).val, _⟩ at h1
            have hsa : (j.succAbove u).val = u.val := m2_succAbove_val_lt j u (by omega)
            have huv : (α.toOrderHom u).val = d.r + k.val := congrArg Fin.val hu
            unfold M2Code.vobj at h1
            rw [dif_neg (show ¬ (α.toOrderHom u).val < d.r by omega),
              dif_pos (show (j.succAbove u).val < (m2Filler c hc).r by
                change _ < c.r + 1; omega)] at h1
            exact nomatch h1
          have hut : u.val - (c.r + 1) < s' + 1 := by
            have : u.val < c.dim + 1 := u.isLt; dsimp [M2Code.dim] at this; omega
          refine ⟨⟨u.val - (c.r + 1), hut⟩, ?_⟩
          have hfe : (⟨c.r + 1 + (u.val - (c.r + 1)), show _ < c.dim + 1 by
              dsimp [M2Code.dim]; omega⟩ : Fin (c.dim + 1)) = u :=
            Fin.ext (show c.r + 1 + (u.val - (c.r + 1)) = u.val by omega)
          exact (congrArg (fun z => (α.toOrderHom z).val) hfe).trans (congrArg Fin.val hu)
        let g : Fin (d.s + 1) → Fin (s' + 1) := fun k => Classical.choose (hpre k)
        have hginj : Function.Injective g := fun k₁ k₂ he => by
          have h1 := Classical.choose_spec (hpre k₁)
          have h2 := Classical.choose_spec (hpre k₂)
          have hfe12 : (⟨c.r + 1 + (g k₁).val, by dsimp [M2Code.dim]; omega⟩ : Fin (c.dim + 1)) =
              ⟨c.r + 1 + (g k₂).val, by dsimp [M2Code.dim]; omega⟩ :=
            Fin.ext (by dsimp; rw [he])
          have h12 : d.r + k₁.val = d.r + k₂.val :=
            h1.symm.trans ((congrArg (fun z => (α.toOrderHom z).val) hfe12).trans h2)
          exact Fin.ext (by omega)
        have hcard := Fintype.card_le_of_injective g hginj
        simp only [Fintype.card_fin] at hcard; omega
      rw [← hfac]
      exact m2Code_mem_of_lt d (Or.inl hds) α hlow

/-- `c.simplex` is NOT in `m2SubOf S` when `c ∉ S` and no element of `S` has `m2Lt c x`. -/
lemma m2Open_not_mem (mk : M2Kit) (x : M2Open) {S : Set M2Open}
    (hxS : x ∉ S) (hmin : ∀ y ∈ S, ¬ m2Lt x.1 y.1) :
    x.1.simplex ∉ (m2SubOf S).obj (Opposite.op ⦋x.1.dim⦌) := by
  rintro (hc2 | hU)
  · exact m2Code_not_mem_c2 x.1 hc2
  · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU
    obtain ⟨⟨y, hyS⟩, hmem⟩ := hU
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hmem
    obtain ⟨α, hα⟩ := hmem
    have hsm : StrictMono α.toOrderHom := mk.nd_sm (m2Code_isNonDeg x.1) hα
    have hno_lt := hmin y hyS
    -- Count `none` vertices: `x.1.s ≤ y.1.s`!
    have hnone_map : ∀ (i : Fin (x.1.dim + 1)), x.1.r ≤ i.val →
        y.1.r + 1 ≤ (α.toOrderHom i).val := by
      intro i hi; by_contra hlt
      have ho := congrArg (fun z => z.obj i) hα
      change (m2Filler y.1 y.2).vobj ⟨(α.toOrderHom i).val, _⟩ = x.1.vobj i at ho
      simp only [M2Code.vobj, dif_pos (show (α.toOrderHom i).val < (m2Filler y.1 y.2).r by change _ < y.1.r + 1; omega),
        dif_neg (show ¬ i.val < x.1.r by omega)] at ho
      exact nomatch ho
    have hsome_map : ∀ (i : Fin (x.1.dim + 1)), i.val < x.1.r →
        (α.toOrderHom i).val < y.1.r + 1 := by
      intro i hi; by_contra hge
      have ho := congrArg (fun z => z.obj i) hα
      change (m2Filler y.1 y.2).vobj ⟨(α.toOrderHom i).val, _⟩ = x.1.vobj i at ho
      simp only [M2Code.vobj, dif_neg (show ¬ (α.toOrderHom i).val < (m2Filler y.1 y.2).r from hge),
        dif_pos hi] at ho
      exact nomatch ho
    have hxs_le : x.1.s ≤ y.1.s := by
      let g : Fin (x.1.s + 1) → Fin (y.1.s + 1) := fun k =>
        ⟨(α.toOrderHom ⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩).val - (y.1.r + 1), by
          have := (α.toOrderHom ⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩).isLt
          have := hnone_map ⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩ (by dsimp; omega)
          dsimp [M2Code.dim] at this ⊢; omega⟩
      have hginj : Function.Injective g := fun k₁ k₂ he => by
        have hv := congrArg Fin.val he
        dsimp only [g] at hv
        have h1 := hnone_map ⟨x.1.r + k₁.val, by dsimp [M2Code.dim]; omega⟩ (by dsimp; omega)
        have h2 := hnone_map ⟨x.1.r + k₂.val, by dsimp [M2Code.dim]; omega⟩ (by dsimp; omega)
        have hae : α.toOrderHom ⟨x.1.r + k₁.val, by dsimp [M2Code.dim]; omega⟩ =
            α.toOrderHom ⟨x.1.r + k₂.val, by dsimp [M2Code.dim]; omega⟩ := Fin.ext (by omega)
        have := congrArg Fin.val (hsm.injective hae); dsimp at this; exact Fin.ext (by omega)
      have := Fintype.card_le_of_injective g hginj
      simp only [Fintype.card_fin] at this; omega
    have hse : x.1.s = y.1.s :=
      le_antisymm hxs_le (by by_contra h; exact hno_lt (Or.inl (by omega)))
    have hxr_le : x.1.r ≤ y.1.r + 1 := by
      let g : Fin x.1.r → Fin (y.1.r + 1) := fun k =>
        ⟨(α.toOrderHom ⟨k.val, by dsimp [M2Code.dim]; have := k.isLt; omega⟩).val,
          hsome_map _ k.isLt⟩
      have hginj : Function.Injective g := fun k₁ k₂ he => by
        have hv : (g k₁).val = (g k₂).val := congrArg Fin.val he
        have hae : α.toOrderHom ⟨k₁.val, by dsimp [M2Code.dim]; have := k₁.isLt; omega⟩ =
            α.toOrderHom ⟨k₂.val, by dsimp [M2Code.dim]; have := k₂.isLt; omega⟩ := Fin.ext hv
        have hke : k₁.val = k₂.val :=
          congrArg (fun z : Fin (x.1.dim + 1) => z.val) (hsm.injective hae)
        exact Fin.ext hke
      have := Fintype.card_le_of_injective g hginj
      simp only [Fintype.card_fin] at this; omega
    have hyr_le : y.1.r ≤ x.1.r := by
      by_contra h; exact hno_lt (Or.inr ⟨hse, Or.inl (by omega)⟩)
    rcases show x.1.r = y.1.r + 1 ∨ x.1.r = y.1.r by omega with hr1 | hr0
    · have hde : x.1.dim = (m2Filler y.1 y.2).dim := by dsimp [M2Code.dim, m2Filler]; omega
      have hα_id : ∀ (i : ℕ) (hi : i < x.1.dim + 1),
          (α.toOrderHom ⟨i, hi⟩).val = i := by
        have hle1 : ∀ i : Fin (x.1.dim + 1), i.val ≤ (α.toOrderHom i).val := fun i => by
          obtain ⟨k, hk⟩ := i; induction k with
          | zero => exact Nat.zero_le _
          | succ k ih =>
            have hk0 : k < x.1.dim + 1 := Nat.lt_of_succ_lt hk
            have hlt : (α.toOrderHom ⟨k, hk0⟩).val < (α.toOrderHom ⟨k + 1, hk⟩).val :=
              hsm (show (⟨k, hk0⟩ : Fin (x.1.dim + 1)) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
            exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk0) hlt)
        have hle2 : ∀ (d : ℕ) (i : ℕ) (hd : i + d = x.1.dim) (hi : i < x.1.dim + 1),
            (α.toOrderHom ⟨i, hi⟩).val ≤ i := by
          intro d; induction d with
          | zero =>
            intro i hd hi
            have := (α.toOrderHom ⟨i, hi⟩).isLt; dsimp [M2Code.dim] at hd this ⊢; omega
          | succ d ih =>
            intro i hd hi
            have h1 := ih (i + 1) (by omega) (by omega)
            have h2 : (α.toOrderHom ⟨i, hi⟩).val <
                (α.toOrderHom ⟨i + 1, show i + 1 < x.1.dim + 1 by omega⟩).val :=
              hsm (Fin.lt_def.mpr (Nat.lt_succ_self i))
            omega
        exact fun i hi => le_antisymm (hle2 (x.1.dim - i) i (by omega) hi) (hle1 ⟨i, hi⟩)
      have hxe : x.1 = m2Filler y.1 y.2 := m2Code_inj_of_simplex hde
        (fun i hi => by
          have ho := (congrArg (fun z => z.obj ⟨i, hi⟩) hα).symm
          change x.1.vobj ⟨i, hi⟩ = (m2Filler y.1 y.2).vobj ⟨(α.toOrderHom ⟨i, hi⟩).val, _⟩ at ho
          exact ho.trans (congrArg (m2Filler y.1 y.2).vobj (Fin.ext (hα_id i hi))))
        (fun i j hij hj => by
          have hm := (congrArg (fun z => (z.map (homOfLE (show (⟨i, by omega⟩ : Fin (x.1.dim + 1)) ≤
            ⟨j, hj⟩ from hij))).bit) hα).symm
          change z2Add (x.1.vbit ⟨i, _⟩) (x.1.vbit ⟨j, hj⟩) =
            z2Add ((m2Filler y.1 y.2).vbit ⟨(α.toOrderHom ⟨i, _⟩).val, _⟩)
              ((m2Filler y.1 y.2).vbit ⟨(α.toOrderHom ⟨j, hj⟩).val, _⟩) at hm
          exact hm.trans (by
            congr 1
            · exact congrArg (m2Filler y.1 y.2).vbit (Fin.ext (hα_id i (by omega)))
            · exact congrArg (m2Filler y.1 y.2).vbit (Fin.ext (hα_id j hj))))
      exact m2Filler_not_isOpen y.2 (hxe ▸ x.2)
    · have hde : x.1.dim = y.1.dim := by dsimp [M2Code.dim]; omega
      let iso : ⦋y.1.dim⦌ ⟶ ⦋x.1.dim⦌ := SimplexCategory.Hom.mk
        ⟨fun i => ⟨i.val, show i.val < x.1.dim + 1 by
          have : i.val < y.1.dim + 1 := i.isLt; omega⟩, fun _ _ h => h⟩
      have hsm' : StrictMono (iso ≫ α).toOrderHom := fun a b hab => hsm (Fin.lt_def.mpr hab)
      obtain ⟨j, hj⟩ := mk.sm_eq_δ (iso ≫ α) hsm'
      have hδ : (nerve M2).δ j (m2Tau y.2) = m2CastSimplex hde x.1.simplex := by
        change (nerve M2).map (SimplexCategory.δ j).op (m2Tau y.2) =
          (nerve M2).map iso.op x.1.simplex
        rw [← hj, op_comp, Functor.map_comp_apply, hα]
      have hjr : j.val < y.1.r + 1 := by
        by_contra hge
        have hne : ∀ k : Fin (x.1.s + 1),
            (α.toOrderHom ⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩).val ≠ j.val := by
          intro k
          have := congrArg (fun f => (f.toOrderHom ⟨y.1.r + k.val,
            by dsimp [M2Code.dim]; omega⟩).val) hj
          change (α.toOrderHom ⟨y.1.r + k.val, _⟩).val = (j.succAbove _).val at this
          have hfe : (⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩ : Fin (x.1.dim + 1)) =
              ⟨y.1.r + k.val, by dsimp [M2Code.dim]; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfe, this]; exact fun e => Fin.succAbove_ne j _ (Fin.ext e)
        let S_tail : Finset (Fin (y.1.s + 1)) :=
          Finset.univ.image fun k : Fin (x.1.s + 1) =>
            (⟨(α.toOrderHom ⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩).val - (y.1.r + 1), by
              have := (α.toOrderHom ⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩).isLt
              have := hnone_map ⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩ (by dsimp; omega)
              dsimp [M2Code.dim] at this ⊢; omega⟩ : Fin (y.1.s + 1))
        have hcard : S_tail.card = x.1.s + 1 := by
          rw [Finset.card_image_of_injective]
          · exact Fintype.card_fin _
          · intro k₁ k₂ he
            have hv := congrArg Fin.val he; dsimp at hv
            have h1 := hnone_map ⟨x.1.r + k₁.val, by dsimp [M2Code.dim]; omega⟩ (by dsimp; omega)
            have h2 := hnone_map ⟨x.1.r + k₂.val, by dsimp [M2Code.dim]; omega⟩ (by dsimp; omega)
            have := congrArg Fin.val (hsm.injective (a₁ := ⟨x.1.r + k₁.val, _⟩)
              (a₂ := ⟨x.1.r + k₂.val, _⟩) (Fin.ext (by omega)))
            dsimp at this; exact Fin.ext (by omega)
        let jtail : Fin (y.1.s + 1) := ⟨j.val - (y.1.r + 1), by
          have := j.isLt; dsimp [M2Code.dim] at this; omega⟩
        have hjnot : jtail ∉ S_tail := by
          rw [Finset.mem_image]; rintro ⟨k, _, he⟩
          have hv := congrArg Fin.val he; dsimp [jtail] at hv
          have h1 := hnone_map ⟨x.1.r + k.val, by dsimp [M2Code.dim]; omega⟩ (by dsimp; omega)
          exact hne k (by omega)
        have hst_ne : S_tail ≠ Finset.univ := fun he =>
          hjnot (by rw [he]; exact Finset.mem_univ jtail)
        have hle := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hst_ne)
        rw [hcard, Finset.card_fin] at hle; omega
      by_cases hje : j.val = y.1.pref
      · have hjf : j = m2OpenFace y.2 := Fin.ext hje
        rw [hjf, m2Tau_δ_open y.2] at hδ
        have hxy : x.1 = y.1 := m2Code_inj_of_simplex hde
          (fun i hi => (congrArg (fun z => z.obj ⟨i, hde ▸ hi⟩) hδ).symm)
          (fun i k hik hk => (congrArg (fun z => (z.map (homOfLE
            (show (⟨i, by omega⟩ : Fin (y.1.dim + 1)) ≤ ⟨k, hde ▸ hk⟩ from hik))).bit) hδ).symm)
        exact hxS (Subtype.ext hxy ▸ hyS)
      · let jr : Fin (y.1.r + 1) := ⟨j.val, hjr⟩
        have hfe : (m2Drop (m2Filler y.1 y.2) jr).simplex = m2CastSimplex hde x.1.simplex :=
          (m2CastSimplex_rfl _).symm.trans ((m2Drop_filler_face y.2 jr).symm.trans hδ)
        have hxd : x.1 = m2Drop (m2Filler y.1 y.2) jr := m2Code_inj_of_simplex hde
          (fun i hi => (congrArg (fun z => z.obj ⟨i, hde ▸ hi⟩) hfe).symm)
          (fun i k hik hk => (congrArg (fun z => (z.map (homOfLE
            (show (⟨i, by omega⟩ : Fin (y.1.dim + 1)) ≤ ⟨k, hde ▸ hk⟩ from hik))).bit) hfe).symm)
        by_cases hjp : j.val < y.1.pref
        · exact hno_lt (Or.inr ⟨hse, Or.inr ⟨hr0, hxd ▸ m2Drop_wt_lt' y.2 hjp⟩⟩)
        · exact m2Drop_not_isOpen_of_gt y.2
            (show y.1.pref < jr.val by change y.1.pref < j.val; omega) (hxd ▸ x.2)

/-- Base open code `c₀ = (r = 0, s = 0)` (`none`), whose filler is `e₀ = (some 0 —false→ none)`. -/
def m2BaseCode : M2Code where
  r := 0
  v := Fin.elim0
  hv a := Fin.elim0 a
  e := Fin.elim0
  s := 0

lemma m2Base_pref : m2BaseCode.pref = 0 :=
  Nat.le_zero.mp (m2Code_pref_le m2BaseCode)

lemma m2Base_isOpen : m2BaseCode.IsOpen := fun hp => absurd hp (by rw [m2Base_pref]; simp [m2BaseCode])

def m2Base : M2Open := ⟨m2BaseCode, m2Base_isOpen⟩

lemma m2Base_min (x : M2Open) (hx : x ≠ m2Base) : m2Lt m2Base.1 x.1 := by
  by_cases hs : 0 < x.1.s
  · exact Or.inl hs
  · by_cases hr : 0 < x.1.r
    · exact Or.inr ⟨(Nat.eq_zero_of_not_pos hs).symm, Or.inl hr⟩
    · exfalso; apply hx; apply Subtype.ext
      exact m2Code_ext (Nat.eq_zero_of_not_pos hr) (Nat.eq_zero_of_not_pos hs)
        (fun _ h => absurd h (by omega)) (fun _ h => absurd h (by omega))

def m2Edge0 : (nerve M2) _⦋1⦌ :=
  ComposableArrows.mk₁ (⟨false, trivial⟩ : (some 0 : M2) ⟶ none)

lemma m2Tau_base_eq : m2Tau m2Base_isOpen = m2Edge0 := by
  have hvb : ∀ k : Fin 2,
      (m2Filler m2BaseCode m2Base_isOpen).vbit ⟨k.val, k.isLt⟩ = false := fun k => by
    fin_cases k
    · change (if h : (0 : ℕ) < 1 then (m2Filler m2BaseCode m2Base_isOpen).e ⟨0, h⟩ else _) = false
      rw [dif_pos Nat.zero_lt_one]
      change (if (0 : ℕ) < m2BaseCode.pref then true
        else if (0 : ℕ) = m2BaseCode.pref then false else _) = false
      rw [m2Base_pref]; rfl
    · change (if h : (1 : ℕ) < 1 then _ else ((1 - 1) % 2 == 1)) = false
      rw [dif_neg (lt_irrefl 1)]; rfl
  refine nerveM2_ext (fun i => ?_) (fun a b hab => ?_)
  · fin_cases i
    · change (if h : (0 : ℕ) < 1 then some ((m2Filler m2BaseCode m2Base_isOpen).v ⟨0, h⟩)
        else none) = some 0
      rw [dif_pos Nat.zero_lt_one]
      change some (if (0 : ℕ) < m2BaseCode.pref then 0
        else if (0 : ℕ) = m2BaseCode.pref then m2BaseCode.pref else _) = some 0
      rw [m2Base_pref]; rfl
    · change (if h : (1 : ℕ) < 1 then some ((m2Filler m2BaseCode m2Base_isOpen).v ⟨1, h⟩)
        else none) = none
      rw [dif_neg (lt_irrefl 1)]
  · change z2Add ((m2Filler m2BaseCode m2Base_isOpen).vbit ⟨a.val, _⟩)
      ((m2Filler m2BaseCode m2Base_isOpen).vbit ⟨b.val, _⟩) = _
    rw [hvb a, hvb b]
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by simp)

lemma m2Edge0_mem {S : Set M2Open} (hb : m2Base ∈ S) :
    m2Edge0 ∈ (m2SubOf S).obj (Opposite.op ⦋1⦌) := by
  right; rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨⟨m2Base, hb⟩, ?_⟩
  rw [← m2Tau_base_eq]; exact Subcomplex.mem_ofSimplex_obj (m2Tau m2Base_isOpen)

lemma m2SubOf_univ : m2SubOf Set.univ = ⊤ := by
  apply Subfunctor.ext; funext n; apply Set.ext; intro x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  induction n using Opposite.rec with | op m =>
  by_cases hc2 : x ∈ nerveC2Sub.obj (Opposite.op ⦋m.len⦌)
  · exact Or.inl hc2
  · obtain ⟨d, α, _, hfac⟩ := m2_factor m.len x hc2
    rw [← hfac]; right; rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    by_cases hd : d.IsOpen
    · refine ⟨⟨⟨d, hd⟩, Set.mem_univ _⟩, ?_⟩
      rw [← m2Tau_δ_open hd]
      exact (Subcomplex.ofSimplex (m2Tau hd)).map α.op
        ((Subcomplex.ofSimplex (m2Tau hd)).map (SimplexCategory.δ _).op
          (Subcomplex.mem_ofSimplex_obj _))
    · obtain ⟨c', hc', hfe, _, _⟩ := m2_unfill d hd
      refine ⟨⟨⟨c', hc'⟩, Set.mem_univ _⟩, ?_⟩
      have hdeq : d.simplex =
          m2CastSimplex (by rw [← hfe]; exact (m2Filler_dim hc').symm) (m2Tau hc') := by
        subst hfe; exact nerveM2_ext (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hdeq]
      exact (Subcomplex.ofSimplex (m2Tau hc')).map α.op
        ((Subcomplex.ofSimplex (m2Tau hc')).map _ (Subcomplex.mem_ofSimplex_obj _))

/-- Key box extension along `nerve C₂ ↪ nerve M₂` via Zorn over lower sets of `M2Open`! -/
lemma m2_box_extend (mk : M2Kit) {E : SSet.{0}} [Quasicategory E] (d : ℕ)
    (f₀ : (boxSub nerveC2Sub d : SSet.{0}) ⟶ E)
    (hc2_iso : ∀ (e : (nerve M2) _⦋1⦌) (he : e ∈ nerveC2Sub.obj (Opposite.op ⦋1⦌)),
      IsQuasiIso (f₀.app (Opposite.op ⦋1⦌)
        ⟨(e, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)), Or.inl he⟩))
    (he0_bdry : ∀ (_ : d ≠ 0),
      have hmem : stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0) ∈
          (boundary.{0} d).obj (Opposite.op ⦋1⦌) :=
        (mk.mem_bdry _).mpr fun hsurj => by
          obtain ⟨t, ht⟩ := hsurj ⟨1, show 1 < d + 1 by omega⟩
          exact absurd (congrArg Fin.val ht) (by simp)
      IsQuasiIso (f₀.app (Opposite.op ⦋1⦌)
        ⟨(m2Edge0, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)), Or.inr hmem⟩)) :
    ∃ f : (nerve M2 ⊗ Δ[d] : SSet.{0}) ⟶ E,
      (boxSub nerveC2Sub d).ι ≫ f = f₀ ∧
      IsQuasiIso (f.app (Opposite.op ⦋1⦌)
        (m2Edge0, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0))) := by
  let c0 : (Δ[d]) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)
  have hsub_mono : ∀ {S₁ S₂ : Set M2Open}, S₁ ⊆ S₂ → m2SubOf S₁ ≤ m2SubOf S₂ :=
    fun h _ _ hx => hx.imp id fun hU => by
      rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU ⊢
      obtain ⟨⟨y, hy⟩, hm⟩ := hU; exact ⟨⟨y, h hy⟩, hm⟩
  have hsub_empty : ∀ {n} {x}, x ∈ (m2SubOf ∅).obj n → x ∈ nerveC2Sub.obj n := by
    intro n x hx; rcases hx with h | h
    · exact h
    · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h; obtain ⟨⟨_, hy⟩, _⟩ := h; exact False.elim hy
  let IsState : ∀ (S : Set M2Open), ((boxSub (m2SubOf S) d : SSet.{0}) ⟶ E) → Prop :=
    fun S g =>
      (∀ x ∈ S, ∀ y : M2Open, m2Lt y.1 x.1 → y ∈ S) ∧
      (∀ (n : SimplexCategoryᵒᵖ) (s) (hs : s ∈ (boxSub nerveC2Sub d).obj n),
        g.app n ⟨s, hs.imp Or.inl id⟩ = f₀.app n ⟨s, hs⟩) ∧
      (∀ hb : m2Base ∈ S, IsQuasiIso (g.app (Opposite.op ⦋1⦌)
        ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hb)⟩))
  let Carrier := { P : Sigma fun S : Set M2Open => (boxSub (m2SubOf S) d : SSet.{0}) ⟶ E //
    IsState P.1 P.2 }
  let rel : Carrier → Carrier → Prop := fun P Q =>
    ∃ h : P.1.1 ⊆ Q.1.1, ∀ (n : SimplexCategoryᵒᵖ) (s)
      (hs : s ∈ (boxSub (m2SubOf P.1.1) d).obj n),
      Q.1.2.app n ⟨s, hs.imp (fun hx => hsub_mono h n hx) id⟩ = P.1.2.app n ⟨s, hs⟩
  let P0 : Carrier :=
    ⟨⟨∅, { app := fun n => TypeCat.ofHom fun s =>
             f₀.app n ⟨s.1, s.2.imp hsub_empty id⟩
           naturality := fun {_ _} β => congrArg TypeCat.ofHom (funext fun s =>
             NatTrans.naturality_apply f₀ β ⟨s.1, s.2.imp hsub_empty id⟩) }⟩,
     ⟨fun _ h => False.elim h, fun _ _ _ => rfl, fun h => False.elim h⟩⟩
  let instPre : Preorder Carrier :=
    { le := rel
      le_refl := fun _ => ⟨Set.Subset.rfl, fun _ _ _ => rfl⟩
      le_trans := fun _ _ _ ⟨h1, e1⟩ ⟨h2, e2⟩ =>
        ⟨Set.Subset.trans h1 h2, fun n s hs =>
          (e2 n s (hs.imp (fun hx => hsub_mono h1 n hx) id)).trans (e1 n s hs)⟩ }
  have hchain : ∀ c : Set Carrier, @IsChain Carrier instPre.le c →
      ∃ ub : Carrier, ∀ P ∈ c, rel P ub := fun c hc => by
    by_cases hne : c.Nonempty
    · obtain ⟨Pb, hPb⟩ := hne
      let S : Set M2Open := ⋃ P : c, P.1.1.1
      have hmemP : ∀ {n} {s : (nerve M2 ⊗ Δ[d]).obj n},
          s ∈ (boxSub (m2SubOf S) d).obj n →
          ∃ P : c, s ∈ (boxSub (m2SubOf P.1.1.1) d).obj n := by
        intro n s hs
        rcases hs with (hc2 | hU) | hB
        · exact ⟨⟨Pb, hPb⟩, Or.inl (Or.inl hc2)⟩
        · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU
          obtain ⟨⟨y, hy⟩, hm⟩ := hU
          rw [Set.mem_iUnion] at hy; obtain ⟨P, hPy⟩ := hy
          refine ⟨P, Or.inl (Or.inr ?_)⟩
          rw [Subfunctor.iSup_obj, Set.mem_iUnion]; exact ⟨⟨y, hPy⟩, hm⟩
        · exact ⟨⟨Pb, hPb⟩, Or.inr hB⟩
      have hcoh : ∀ {n} (s) (P₁ P₂ : c)
          (h₁ : s ∈ (boxSub (m2SubOf P₁.1.1.1) d).obj n)
          (h₂ : s ∈ (boxSub (m2SubOf P₂.1.1.1) d).obj n),
          P₁.1.1.2.app n ⟨s, h₁⟩ = P₂.1.1.2.app n ⟨s, h₂⟩ := fun s P₁ P₂ h₁ h₂ => by
        rcases hc.total P₁.2 P₂.2 with ⟨_, e⟩ | ⟨_, e⟩
        · exact (e _ s h₁).symm
        · exact e _ s h₂
      let gS : (boxSub (m2SubOf S) d : SSet.{0}) ⟶ E :=
        { app := fun n => TypeCat.ofHom fun s =>
            (Classical.choose (hmemP s.2)).1.1.2.app n ⟨s.1, Classical.choose_spec (hmemP s.2)⟩
          naturality := fun {n₁ n₂} β => by
            apply congrArg TypeCat.ofHom; funext s
            let P₁ := Classical.choose (hmemP s.2)
            have h₁ := Classical.choose_spec (hmemP s.2)
            let s₂ := (nerve M2 ⊗ Δ[d]).map β s.1
            let P₂ := Classical.choose (hmemP ((boxSub (m2SubOf S) d).map β s.2))
            have h₂ := Classical.choose_spec (hmemP ((boxSub (m2SubOf S) d).map β s.2))
            exact (hcoh s₂ P₂ P₁ h₂ ((boxSub (m2SubOf P₁.1.1.1) d).map β h₁)).trans
              (NatTrans.naturality_apply P₁.1.1.2 β ⟨s.1, h₁⟩) }
      have hS_app : ∀ {n} (s) (hs : s ∈ (boxSub (m2SubOf S) d).obj n)
          (Q : c) (hQ : s ∈ (boxSub (m2SubOf Q.1.1.1) d).obj n),
          gS.app n ⟨s, hs⟩ = Q.1.1.2.app n ⟨s, hQ⟩ := fun s hs Q hQ =>
        hcoh s (Classical.choose (hmemP hs)) Q (Classical.choose_spec (hmemP hs)) hQ
      refine ⟨⟨⟨S, gS⟩, ?_, ?_, ?_⟩, fun P hP =>
        let hsub : P.1.1 ⊆ S := Set.subset_iUnion (fun Q : c => Q.1.1.1) ⟨P, hP⟩
        ⟨hsub, fun n s hs => hS_app s (hs.imp (fun hx => hsub_mono hsub n hx) id) ⟨P, hP⟩ hs⟩⟩
      · intro x hx y hlt
        rw [Set.mem_iUnion] at hx ⊢; obtain ⟨P, hPx⟩ := hx
        exact ⟨P, P.1.2.1 x hPx y hlt⟩
      · intro n s hs
        exact (hS_app s (hs.imp Or.inl id) ⟨Pb, hPb⟩ (hs.imp Or.inl id)).trans (Pb.2.2.1 n s hs)
      · intro hb
        have hb' := hb; rw [Set.mem_iUnion] at hb'; obtain ⟨P, hPb'⟩ := hb'
        have he : gS.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hb)⟩ =
            P.1.1.2.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hPb')⟩ :=
          hS_app (m2Edge0, c0) (Or.inl (m2Edge0_mem hb)) P (Or.inl (m2Edge0_mem hPb'))
        exact Eq.mp (congrArg IsQuasiIso he.symm) (P.1.2.2.2 hPb')
    · exact ⟨P0, fun P hP => absurd ⟨P, hP⟩ hne⟩
  obtain ⟨M, _, hmax⟩ := @zorn_le_nonempty₀ Carrier instPre Set.univ
    (fun c _ hc _ _ => let ⟨ub, hub⟩ := hchain c hc; ⟨ub, Set.mem_univ _, hub⟩)
    P0 (Set.mem_univ _)
  have hSuniv : M.1.1 = Set.univ := by
    by_contra hne
    have hcompl : (M.1.1ᶜ : Set M2Open).Nonempty := Set.nonempty_compl.mpr hne
    let wfOpen : WellFounded (fun a b : M2Open => m2Lt a.1 b.1) :=
      InvImage.wf Subtype.val m2Lt_wf
    let x : M2Open := wfOpen.min M.1.1ᶜ hcompl
    have hx_not : x ∉ M.1.1 := wfOpen.min_mem M.1.1ᶜ hcompl
    have hx_low : ∀ y : M2Open, m2Lt y.1 x.1 → y ∈ M.1.1 := fun y hlt => by
      by_contra hy; exact wfOpen.not_lt_min M.1.1ᶜ hy hlt
    have hx_min : ∀ y ∈ M.1.1, ¬ m2Lt x.1 y.1 := fun y hy hlt =>
      hx_not (M.2.1 y hy x hlt)
    let S' : Set M2Open := insert x M.1.1
    have hsup_eq : m2SubOf M.1.1 ⊔ Subcomplex.ofSimplex (m2Tau x.2) = m2SubOf S' := by
      apply Subfunctor.ext; funext n; apply Set.ext; intro z
      constructor
      · rintro ((hc2 | hU) | hτ)
        · exact Or.inl hc2
        · right; rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU ⊢
          obtain ⟨⟨y, hy⟩, hm⟩ := hU; exact ⟨⟨y, Set.mem_insert_of_mem x hy⟩, hm⟩
        · right; rw [Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨x, Set.mem_insert x _⟩, hτ⟩
      · rintro (hc2 | hU)
        · exact Or.inl (Or.inl hc2)
        · rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hU
          obtain ⟨⟨y, rfl | hy⟩, hm⟩ := hU
          · exact Or.inr hm
          · left; right; rw [Subfunctor.iSup_obj, Set.mem_iUnion]; exact ⟨⟨y, hy⟩, hm⟩
    have hstep : ∃ g' : (boxSub (m2SubOf S') d : SSet.{0}) ⟶ E,
        (∀ (n : SimplexCategoryᵒᵖ) (s) (hs : s ∈ (boxSub (m2SubOf M.1.1) d).obj n),
          g'.app n ⟨s, hs.imp (fun h => hsub_mono (Set.subset_insert x _) n h) id⟩ =
            M.1.2.app n ⟨s, hs⟩) ∧
        (∀ hb : m2Base ∈ S', IsQuasiIso (g'.app (Opposite.op ⦋1⦌)
          ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hb)⟩)) := by
      by_cases hqd : x.1.dim ≠ 0 ∨ d ≠ 0
      · obtain ⟨f₁, hf₁⟩ := mk.box_attach (m2SubOf M.1.1) d x.1.dim (m2OpenFace x.2)
          (m2OpenFace_lt x.2) hqd (m2Tau x.2)
          (m2CastSimplex_isNonDeg _ (m2Code_isNonDeg _))
          (by rw [m2Tau_δ_open x.2]; exact m2Code_isNonDeg x.1)
          (by rw [m2Tau_δ_open x.2]; exact m2Open_not_mem mk x hx_not hx_min)
          (m2Tau_faces_mem x.2 hx_low)
          M.1.2
          (fun hp0 => by
            by_cases hxb : x = m2Base
            · -- Then `x.1.dim = 0`, so `d ≠ 0`, and `c0 ∈ ∂Δ[d]`!
              have hd : d ≠ 0 := hqd.resolve_left (by rw [hxb]; intro h; exact h rfl)
              have hcb : c0 ∈ (boundary.{0} d).obj (Opposite.op ⦋1⦌) :=
                (mk.mem_bdry _).mpr fun hsurj => by
                  obtain ⟨t, ht⟩ := hsurj ⟨1, show 1 < d + 1 by omega⟩
                  exact Nat.zero_ne_one (congrArg Fin.val ht)
              have he01 : (nerve M2).map (edge01 x.1.dim).op (m2Tau x.2) = m2Edge0 := by
                have hgen : ∀ (z : M2Open), z = m2Base →
                    (nerve M2).map (edge01 z.1.dim).op (m2Tau z.2) = m2Edge0 := by
                  rintro _ rfl
                  have hid : edge01 m2Base.1.dim = 𝟙 ⦋1⦌ := by
                    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
                    fin_cases i <;> rfl
                  have h1 : (nerve M2).map (edge01 m2Base.1.dim).op (m2Tau m2Base_isOpen) =
                      (nerve M2).map (𝟙 (Opposite.op ⦋1⦌)) (m2Tau m2Base_isOpen) :=
                    congrArg (fun k : ⦋1⦌ ⟶ ⦋1⦌ => (nerve M2).map k.op (m2Tau m2Base_isOpen)) hid
                  have h2 : (nerve M2).map (𝟙 (Opposite.op ⦋1⦌)) (m2Tau m2Base_isOpen) =
                      m2Tau m2Base_isOpen := by rw [(nerve M2).map_id]; rfl
                  exact h1.trans (h2.trans m2Tau_base_eq)
                exact hgen x hxb
              refine ⟨Or.inr hcb, ?_⟩
              have hev : M.1.2.app (Opposite.op ⦋1⦌)
                  ⟨((nerve M2).map (edge01 x.1.dim).op (m2Tau x.2), c0), Or.inr hcb⟩ =
                  f₀.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inr hcb⟩ :=
                (congrArg (M.1.2.app (Opposite.op ⦋1⦌))
                  (Subtype.ext (show ((nerve M2).map (edge01 x.1.dim).op (m2Tau x.2), c0) =
                    (m2Edge0, c0) from Prod.ext he01 rfl))).trans (M.2.2.1 _ _ (Or.inr hcb))
              rw [hev]; exact he0_bdry hd
            · -- `x ≠ m2Base` and `x.1.pref = 0`!
              by_cases hxr : 0 < x.1.r
              · -- `edge01(m2Tau x.2) ∈ nerveC2Sub`!
                have hc2 : (nerve M2).map (edge01 x.1.dim).op (m2Tau x.2) ∈
                    nerveC2Sub.obj (Opposite.op ⦋1⦌) := fun i => by
                  change ((m2Filler x.1 x.2).vobj ⟨((edge01 x.1.dim).toOrderHom i).val, _⟩).isSome =
                    true
                  have hilt : ((edge01 x.1.dim).toOrderHom i).val < x.1.r + 1 := by
                    fin_cases i
                    · exact Nat.zero_lt_succ _
                    · exact Nat.succ_lt_succ hxr
                  change (if h : ((edge01 x.1.dim).toOrderHom i).val < x.1.r + 1 then
                    some ((m2Filler x.1 x.2).v ⟨_, h⟩) else none).isSome = true
                  rw [dif_pos hilt]; rfl
                refine ⟨Or.inl (Or.inl hc2), ?_⟩
                exact Eq.mp (congrArg IsQuasiIso (M.2.2.1 _ _ (Or.inl hc2)).symm) (hc2_iso _ hc2)
              · -- `x.1.r = 0`, `x.1.s ≥ 1`: `edge01(m2Tau x.2) = m2Edge0` and `m2Base ∈ M.1.1`!
                have hbM : m2Base ∈ M.1.1 := hx_low m2Base (m2Base_min x hxb)
                have hr0 : x.1.r = 0 := Nat.eq_zero_of_not_pos hxr
                have hpz : x.1.pref = 0 := by have := m2Code_pref_le x.1; omega
                have he01 : (nerve M2).map (edge01 x.1.dim).op (m2Tau x.2) = m2Edge0 := by
                  have hvb : ∀ i : Fin 2,
                      (m2Filler x.1 x.2).vbit ⟨((edge01 x.1.dim).toOrderHom i).val, by
                        fin_cases i <;> dsimp [edge01, m2Filler, M2Code.dim] <;> omega⟩ = false := by
                    intro i; fin_cases i
                    · change (m2Filler x.1 x.2).vbit ⟨0, _⟩ = false
                      simp [M2Code.vbit, m2Filler, hr0, hpz]
                    · change (m2Filler x.1 x.2).vbit ⟨1, _⟩ = false
                      simp [M2Code.vbit, m2Filler, hr0]
                  refine nerveM2_ext (fun i => ?_) (fun a b hab => ?_)
                  · fin_cases i
                    · change (m2Filler x.1 x.2).vobj ⟨0, _⟩ = some 0
                      simp [M2Code.vobj, m2Filler, hr0, hpz]
                    · change (m2Filler x.1 x.2).vobj ⟨1, _⟩ = none
                      simp [M2Code.vobj, m2Filler, hr0]
                  · fin_cases a <;> fin_cases b
                    · exact (congrArg₂ z2Add (hvb 0) (hvb 0))
                    · exact (congrArg₂ z2Add (hvb 0) (hvb 1))
                    · exact absurd hab (by simp)
                    · exact (congrArg₂ z2Add (hvb 1) (hvb 1))
                have hmem : (nerve M2).map (edge01 x.1.dim).op (m2Tau x.2) ∈
                    (m2SubOf M.1.1).obj (Opposite.op ⦋1⦌) := he01.symm ▸ m2Edge0_mem hbM
                refine ⟨Or.inl hmem, ?_⟩
                have heq : M.1.2.app (Opposite.op ⦋1⦌) ⟨(_, c0), Or.inl hmem⟩ =
                    M.1.2.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hbM)⟩ :=
                  congrArg (M.1.2.app _) (Subtype.ext (Prod.ext he01 rfl))
                rw [heq]; exact M.2.2.2 hbM)
        let g' : (boxSub (m2SubOf S') d : SSet.{0}) ⟶ E :=
          { app := fun n => TypeCat.ofHom fun s =>
              f₁.app n ⟨s.1, s.2.imp (fun h => hsup_eq.symm ▸ h) id⟩
            naturality := fun {_ _} β => congrArg TypeCat.ofHom (funext fun s =>
              NatTrans.naturality_apply f₁ β ⟨s.1, s.2.imp (fun h => hsup_eq.symm ▸ h) id⟩) }
        refine ⟨g', fun n s hs => hf₁ n s hs, fun hb => ?_⟩
        have hb' := hb; rcases hb' with hbx | hbM
        · -- `m2Base = x`, so `d ≠ 0` and `c0 ∈ ∂Δ[d]`!
          have hd : d ≠ 0 := hqd.resolve_left (by rw [← hbx]; intro h; exact h rfl)
          have hcb : c0 ∈ (boundary.{0} d).obj (Opposite.op ⦋1⦌) :=
            (mk.mem_bdry _).mpr fun hsurj => by
              obtain ⟨t, ht⟩ := hsurj ⟨1, show 1 < d + 1 by omega⟩
              exact Nat.zero_ne_one (congrArg Fin.val ht)
          have he : g'.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hb)⟩ =
              f₀.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inr hcb⟩ :=
            (congrArg (g'.app (Opposite.op ⦋1⦌)) (Subtype.ext rfl)).trans
              ((hf₁ _ _ (Or.inr hcb)).trans (M.2.2.1 _ _ (Or.inr hcb)))
          rw [he]; exact he0_bdry hd
        · have he : g'.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hb)⟩ =
              M.1.2.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hbM)⟩ :=
            hf₁ _ _ (Or.inl (m2Edge0_mem hbM))
          rw [he]; exact M.2.2.2 hbM
      · -- `x.1.dim = 0 ∧ d = 0`: `x = m2Base` and `d = 0`! Attach `m2Edge0` via degenerate `σ 0`!
        push Not at hqd; obtain ⟨hdim0, hd0⟩ := hqd
        subst hd0
        have hxb : x = m2Base := by
          by_contra hnb
          have hmin := m2Base_min x hnb
          have h00 : x.1.r + x.1.s = 0 := hdim0
          rcases hmin with hs | ⟨_, hr | ⟨hr, hw⟩⟩
          · change 0 < x.1.s at hs; omega
          · change 0 < x.1.r at hr; omega
          · change 0 < x.1.wt at hw
            have hr0 : x.1.r = 0 := hr.symm
            have hcard : x.1.wt ≤ Fintype.card (Fin x.1.r) := Finset.card_le_univ _
            rw [Fintype.card_fin, hr0] at hcard; omega
        have hbx_not : m2Base ∉ M.1.1 := hxb ▸ hx_not
        have hbx_low : ∀ y : M2Open, m2Lt y.1 m2Base.1 → y ∈ M.1.1 := hxb ▸ hx_low
        have hbx_min : ∀ y ∈ M.1.1, ¬ m2Lt m2Base.1 y.1 := hxb ▸ hx_min
        have hsup_base : m2SubOf M.1.1 ⊔ Subcomplex.ofSimplex (m2Tau m2Base_isOpen) =
            m2SubOf S' :=
          (congrArg (fun z : M2Open => m2SubOf M.1.1 ⊔ Subcomplex.ofSimplex (m2Tau z.2))
            hxb.symm).trans hsup_eq
        have hbdry_empty : ∀ {n : SimplexCategoryᵒᵖ} (y : (Δ[0]).obj n),
            y ∉ (boundary.{0} 0).obj n := fun {n} y hy => by
          have hy' : stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} y) ∈
              (boundary.{0} 0).obj (Opposite.op n.unop) := by
            rw [Equiv.symm_apply_apply]; exact hy
          exact (mk.mem_bdry _).mp hy' fun j => ⟨0, Fin.ext
            ((Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).trans
              (Nat.lt_one_iff.mp (show _ < 1 from j.isLt)).symm)⟩
        let pt : ∀ n : SimplexCategoryᵒᵖ, (Δ[0]).obj n := fun n =>
          stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)
        have hpt_u : ∀ {n} (y : (Δ[0]).obj n), y = pt n := fun y =>
          stdSimplex.objEquiv.{0}.injective (by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
            exact Fin.ext ((Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).trans
              (Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).symm))
        let h0 : ((m2SubOf M.1.1 : (nerve M2).Subcomplex) : SSet.{0}) ⟶ E :=
          { app := fun n => TypeCat.ofHom fun z => M.1.2.app n ⟨(z.1, pt n), Or.inl z.2⟩
            naturality := fun {n₁ n₂} β => congrArg TypeCat.ofHom (funext fun z =>
              (congrArg (M.1.2.app n₂) (Subtype.ext (Prod.ext rfl (hpt_u _).symm))).trans
                (NatTrans.naturality_apply M.1.2 β ⟨(z.1, pt n₁), Or.inl z.2⟩)) }
        let v0 : (nerve M2) _⦋0⦌ := (nerve M2).δ 1 (m2Tau m2Base_isOpen)
        have hv0 : v0 ∈ (m2SubOf M.1.1).obj (Opposite.op ⦋0⦌) :=
          m2Tau_faces_mem m2Base_isOpen hbx_low 1 (by
            intro e; have := congrArg Fin.val e
            simp [m2OpenFace, m2Base_pref] at this)
        let w : E _⦋1⦌ := E.σ 0 (h0.app (Opposite.op ⦋0⦌) ⟨v0, hv0⟩)
        obtain ⟨h1, hh1_ext, hh1_τ⟩ := mk.horn_attach (m2SubOf M.1.1) (m2OpenFace m2Base_isOpen)
          (m2Tau m2Base_isOpen)
          (m2CastSimplex_isNonDeg _ (m2Code_isNonDeg _))
          (by rw [m2Tau_δ_open m2Base_isOpen]; exact m2Code_isNonDeg _)
          (by rw [m2Tau_δ_open m2Base_isOpen]; exact m2Open_not_mem mk m2Base hbx_not hbx_min)
          (m2Tau_faces_mem m2Base_isOpen hbx_low)
          h0 w
          (fun j hj => by
            have hj1 : j = 1 := by
              fin_cases j
              · exact absurd (Fin.ext m2Base_pref.symm) hj
              · rfl
            subst hj1
            change (E.map (SimplexCategory.σ 0).op ≫
              E.map (SimplexCategory.δ (0 : Fin 1).succ).op) _ = _
            rw [← E.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, E.map_id]; rfl)
        let g' : (boxSub (m2SubOf S') 0 : SSet.{0}) ⟶ E :=
          { app := fun n => TypeCat.ofHom fun s =>
              h1.app n ⟨s.1.1, hsup_base.symm ▸ s.2.resolve_right (hbdry_empty s.1.2)⟩
            naturality := fun {_ _} β => congrArg TypeCat.ofHom (funext fun s =>
              NatTrans.naturality_apply h1 β
                ⟨s.1.1, hsup_base.symm ▸ s.2.resolve_right (hbdry_empty s.1.2)⟩) }
        refine ⟨g', fun n s hs => ?_, fun hb => ?_⟩
        · have hm : s.1 ∈ (m2SubOf M.1.1).obj n := hs.resolve_right (hbdry_empty s.2)
          exact (hh1_ext n s.1 hm).trans
            (congrArg (M.1.2.app n) (Subtype.ext (Prod.ext rfl (hpt_u s.2).symm)))
        · have he : g'.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, c0), Or.inl (m2Edge0_mem hb)⟩ = w := by
            change h1.app (Opposite.op ⦋1⦌) ⟨m2Edge0, _⟩ = w
            refine Eq.trans ?_ hh1_τ
            exact congrArg (h1.app (Opposite.op ⦋1⦌)) (Subtype.ext m2Tau_base_eq.symm)
          rw [he]; exact mk.qiso_id _
    obtain ⟨g', hg'_ext, hg'_iso⟩ := hstep
    let M' : Carrier :=
      ⟨⟨S', g'⟩,
       ⟨fun y hy z hlt => by
          rcases hy with rfl | hyM
          · exact Set.mem_insert_of_mem x (hx_low z hlt)
          · exact Set.mem_insert_of_mem x (M.2.1 y hyM z hlt),
        fun n s hs => (hg'_ext n s (hs.imp Or.inl id)).trans (M.2.2.1 n s hs),
        hg'_iso⟩⟩
    have hle : rel M M' := ⟨Set.subset_insert x _, hg'_ext⟩
    have hge : rel M' M := hmax.le_of_ge (Set.mem_univ M') hle
    exact hx_not (hge.1 (Set.mem_insert x _))
  have htop : ∀ n (x : (nerve M2).obj n), x ∈ (m2SubOf M.1.1).obj n := fun n x => by
    rw [hSuniv, m2SubOf_univ]; trivial
  refine ⟨{ app := fun n => TypeCat.ofHom fun s => M.1.2.app n ⟨s, Or.inl (htop n s.1)⟩
            naturality := fun {_ _} β => congrArg TypeCat.ofHom (funext fun s =>
              NatTrans.naturality_apply M.1.2 β ⟨s, Or.inl (htop _ s.1)⟩) }, ?_, ?_⟩
  · apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
    exact M.2.2.1 n s.1 s.2
  · exact M.2.2.2 (hSuniv.symm ▸ Set.mem_univ m2Base)

/-! ### 2. Restriction `funInv WM₂ E ⟶ funInv W₂ E` is a trivial Kan fibration! -/

def inclC2Pre (E : SSet.{0}) : funInv WM2 E ⟶ funInv W2 E :=
  Subcomplex.lift ((funInvSubcomplex WM2 E).ι ≫ ssetPre (nerveFunctor.map inclC2.toCatHom) E)
    (fun n _ hσ v _ _ w _ => by
      obtain ⟨τ, rfl⟩ := hσ
      let g : nerve M2 ⟶ E := homOfZeroSimplex ((ssetFun (nerve M2) E).map v.op τ.1)
      have hg : InvertsMorphisms WM2 E g := τ.2 v
      have hev : homOfZeroSimplex ((ssetFun (nerve C2) E).map v.op
          ((ssetPre (nerveFunctor.map inclC2.toCatHom) E).app n τ.1)) =
          nerveFunctor.map inclC2.toCatHom ≫ g :=
        NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun _ => rfl))
      have hnat : inclC2.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of M2) =
          nerveFunctorCompHoFunctorIso.inv.app (Cat.of C2) ≫
            hoFunctor.map (nerveFunctor.map inclC2.toCatHom) := by
        change (𝟭 Cat).map inclC2.toCatHom ≫ _ = _ ≫ (nerveFunctor ⋙ hoFunctor).map inclC2.toCatHom
        exact nerveFunctorCompHoFunctorIso.inv.naturality inclC2.toCatHom
      have hcomp : nerveFunctorCompHoFunctorIso.inv.app (Cat.of C2) ≫
          hoFunctor.map (nerveFunctor.map inclC2.toCatHom ≫ g) =
          inclC2.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of M2) ≫ hoFunctor.map g :=
        (congrArg (_ ≫ ·) (hoFunctor.map_comp _ g)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hnat.symm).trans (Category.assoc _ _ _)))
      have hiso : IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of C2) ≫
          hoFunctor.map (nerveFunctor.map inclC2.toCatHom ≫ g)).toFunctor.map w) :=
        (congrArg (fun K : Cat.of C2 ⟶ hoFunctor.obj E => IsIso (K.toFunctor.map w))
          hcomp).to_iff.mpr (hg (inclC2.map w) trivial)
      exact (congrArg (fun k : nerve C2 ⟶ E =>
        IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of C2) ≫
          hoFunctor.map k).toFunctor.map w)) hev).to_iff.mpr hiso)

def unliftC2 {n : SimplexCategoryᵒᵖ} (c : (nerve M2).obj n)
    (hc : c ∈ nerveC2Sub.obj n) : (nerve C2).obj n where
  obj i := (c.obj i).get (hc i)
  map {i j} f :=
    ⟨(c.map f).bit, by
      have hv := (c.map f).valid
      have hmv : ∀ {ox oy : M2} {b : Bool}, m2Valid ox oy b →
          ∀ {mx my : ℕ}, ox = some mx → oy = some my → mx < my ∨ (mx = my ∧ b = false) := by
        rintro _ _ _ h _ _ rfl rfl; exact h
      exact hmv hv (Option.some_get (hc i)).symm (Option.some_get (hc j)).symm⟩
  map_id i := by change C2Hom.mk (c.map (𝟙 i)).bit _ = _; rw [c.map_id]; rfl
  map_comp f g := by
    change C2Hom.mk (c.map (f ≫ g)).bit _ = C2Hom.mk (z2Add (c.map f).bit (c.map g).bit) _
    rw [c.map_comp]; rfl

lemma homOfZeroSimplex_mk1 {C : Type} [SmallCategory C] {E : SSet.{0}} {d : ℕ}
    (f : nerve C ⊗ Δ[d] ⟶ E) (v : ⦋0⦌ ⟶ ⦋d⦌) {X Y : C} (w : X ⟶ Y) :
    (homOfZeroSimplex ((ssetFun (nerve C) E).map v.op f)).app (Opposite.op ⦋1⦌)
      (ComposableArrows.mk₁ w) =
    f.app (Opposite.op ⦋1⦌)
      (ComposableArrows.mk₁ w,
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ (v.toOrderHom 0))) := by
  change f.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ w, _) = _
  refine congrArg (fun y => f.app (Opposite.op ⦋1⦌) ((ComposableArrows.mk₁ w, y) :
    (nerve C ⊗ Δ[d]) _⦋1⦌)) ?_
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  exact congrArg (fun z : Fin 1 => v.toOrderHom z) (Subsingleton.elim _ 0)

lemma inclC2Pre_isTrivialFib (mk : M2Kit) (E : SSet.{0}) [Quasicategory E] :
    IsTrivialFib (inclC2Pre E) := by
  intro d u v hcomm
  -- Build `f₀ : boxSub nerveC2Sub d ⟶ E` from `v` on `nerveC2Sub × Δ[d]` and `u` on `nerve M2 × ∂Δ[d]`!
  let vHom : nerve C2 ⊗ Δ[d] ⟶ E := (v.app (Opposite.op ⦋d⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))).1
  have hv_compat : ∀ {n : SimplexCategoryᵒᵖ} (c : (nerve M2).obj n)
      (hc : c ∈ nerveC2Sub.obj n) (y : (Δ[d]).obj n) (hy : y ∈ (∂Δ[d]).obj n),
      vHom.app n (unliftC2 c hc, y) = (u.app n ⟨y, hy⟩).1.app n
        (c, stdSimplex.objEquiv.symm (𝟙 n.unop)) := by
    intro n c hc y hy
    have h1 := congrArg (fun k => (k.app n ⟨y, hy⟩).1.app n
      (unliftC2 c hc, stdSimplex.objEquiv.symm (𝟙 n.unop))) hcomm
    have hnat := congrArg (fun z => z.1.app n (unliftC2 c hc, stdSimplex.objEquiv.symm (𝟙 n.unop)))
      (NatTrans.naturality_apply v (stdSimplex.objEquiv y).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)))
    have hy_eq : (Δ[d]).map (stdSimplex.objEquiv y).op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)) = y :=
      stdSimplex.objEquiv.{0}.injective (Category.comp_id (stdSimplex.objEquiv.{0} y))
    have h2 : (v.app n y).1.app n (unliftC2 c hc, stdSimplex.objEquiv.symm (𝟙 n.unop)) =
        vHom.app n (unliftC2 c hc, y) := by
      rw [← hy_eq, hnat]
      refine congrArg (fun z => vHom.app n ((unliftC2 c hc, z) : (nerve C2 ⊗ Δ[d]).obj n)) ?_
      apply stdSimplex.objEquiv.{0}.injective
      exact (Category.id_comp (stdSimplex.objEquiv.{0} y)).trans
        (Category.comp_id (stdSimplex.objEquiv.{0} y)).symm
    refine h2.symm.trans (h1.symm.trans ?_)
    change (u.app n ⟨y, hy⟩).1.app n
      ((nerveFunctor.map inclC2.toCatHom).app n (unliftC2 c hc), _) = _
    refine congrArg (fun z => (u.app n ⟨y, hy⟩).1.app n ((z, _) : (nerve M2 ⊗ _).obj n)) ?_
    induction n using Opposite.rec with | op m =>
    exact nerveM2_ext (fun i => Option.some_get (hc i)) (fun _ _ _ => rfl)
  classical
  let eval₀ : ∀ n (s : (boxSub nerveC2Sub d : SSet.{0}).obj n), E.obj n := fun n s =>
    if hc : s.1.1 ∈ nerveC2Sub.obj n then vHom.app n (unliftC2 s.1.1 hc, s.1.2)
    else (u.app n ⟨s.1.2, s.2.resolve_left hc⟩).1.app n
      (s.1.1, stdSimplex.objEquiv.symm (𝟙 n.unop))
  have heval_bdry : ∀ n (c : (nerve M2).obj n) (y : (Δ[d]).obj n) (hy : y ∈ (∂Δ[d]).obj n) (hs),
      eval₀ n ⟨(c, y), hs⟩ =
        (u.app n ⟨y, hy⟩).1.app n (c, stdSimplex.objEquiv.symm (𝟙 n.unop)) := by
    intro n c y hy hs
    by_cases hc : c ∈ nerveC2Sub.obj n
    · exact (dif_pos hc).trans (hv_compat c hc y hy)
    · exact dif_neg hc
  let f₀ : (boxSub nerveC2Sub d : SSet.{0}) ⟶ E :=
    { app := fun n => TypeCat.ofHom (eval₀ n)
      naturality := fun {n₁ n₂} β => by
        apply congrArg TypeCat.ofHom; funext s
        by_cases hc : s.1.1 ∈ nerveC2Sub.obj n₁
        · have hc₂ : (nerve M2).map β s.1.1 ∈ nerveC2Sub.obj n₂ := nerveC2Sub.map β hc
          have h1 : eval₀ n₂ ((boxSub nerveC2Sub d : SSet.{0}).map β s) =
              vHom.app n₂ (unliftC2 ((nerve M2).map β s.1.1) hc₂, (Δ[d]).map β s.1.2) := dif_pos hc₂
          have h2 : eval₀ n₁ s = vHom.app n₁ (unliftC2 s.1.1 hc, s.1.2) := dif_pos hc
          exact h1.trans (NatTrans.naturality_apply vHom β
            ((unliftC2 s.1.1 hc, s.1.2) : (nerve C2 ⊗ Δ[d]).obj n₁) |>.trans
            (congrArg (E.map β) h2.symm))
        · have hy : s.1.2 ∈ (∂Δ[d]).obj n₁ := s.2.resolve_left hc
          have hy₂ : (Δ[d]).map β s.1.2 ∈ (∂Δ[d]).obj n₂ := (∂Δ[d]).map β hy
          refine (heval_bdry n₂ ((nerve M2).map β s.1.1) ((Δ[d]).map β s.1.2) hy₂ _).trans
            (Eq.trans ?_ (congrArg (E.map β) (heval_bdry n₁ s.1.1 s.1.2 hy s.2).symm))
          have hnat_u := congrArg (fun z => z.1.app n₂
              ((nerve M2).map β s.1.1, stdSimplex.objEquiv.symm (𝟙 n₂.unop)))
            (NatTrans.naturality_apply u β ⟨s.1.2, hy⟩)
          refine hnat_u.trans ?_
          have hnat_g := NatTrans.naturality_apply (u.app n₁ ⟨s.1.2, hy⟩).1 β
            ((s.1.1, stdSimplex.objEquiv.symm (𝟙 n₁.unop)) : (nerve M2 ⊗ _).obj n₁)
          refine Eq.trans ?_ hnat_g
          refine congrArg (fun z => (u.app n₁ ⟨s.1.2, hy⟩).1.app n₂
            (((nerve M2).map β s.1.1, z) : (nerve M2 ⊗ _).obj n₂)) ?_
          apply stdSimplex.objEquiv.injective
          exact (Category.id_comp β.unop).trans (Category.comp_id β.unop).symm }
  have hc2_iso : ∀ (e : (nerve M2) _⦋1⦌) (he : e ∈ nerveC2Sub.obj (Opposite.op ⦋1⦌)),
      IsQuasiIso (f₀.app (Opposite.op ⦋1⦌)
        ⟨(e, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)), Or.inl he⟩) := by
    intro e he
    have hf : f₀.app (Opposite.op ⦋1⦌)
        ⟨(e, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)), Or.inl he⟩ =
        vHom.app (Opposite.op ⦋1⦌)
          (unliftC2 e he, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)) := dif_pos he
    rw [hf]
    let eC := unliftC2 e he
    have heC : eC = ComposableArrows.mk₁ eC.hom :=
      ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    have hve : vHom.app (Opposite.op ⦋1⦌)
        (eC, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)) =
        vHom.app (Opposite.op ⦋1⦌)
          (ComposableArrows.mk₁ eC.hom,
            stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)) :=
      congrArg (fun z => vHom.app (Opposite.op ⦋1⦌) ((z, _) : (nerve C2 ⊗ Δ[d]) _⦋1⦌)) heC
    rw [hve]
    let v0 : ⦋0⦌ ⟶ ⦋d⦌ := SimplexCategory.const ⦋0⦌ ⦋d⦌ 0
    have hinv := (v.app (Opposite.op ⦋d⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌))).2 v0 eC.hom trivial
    rw [mk.nerve_inv_iff] at hinv
    exact Eq.mp (congrArg IsQuasiIso (homOfZeroSimplex_mk1 vHom v0 eC.hom)) hinv
  have he0_bdry : ∀ (hd : d ≠ 0),
      IsQuasiIso (f₀.app (Opposite.op ⦋1⦌)
        ⟨(m2Edge0, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0)), Or.inr
          ((mk.mem_bdry _).mpr fun hsurj => by
            obtain ⟨t, ht⟩ := hsurj ⟨1, show 1 < d + 1 by omega⟩
            exact absurd (congrArg Fin.val ht) (by simp))⟩) := by
    intro hd
    have hmem : stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0) ∈
        (boundary.{0} d).obj (Opposite.op ⦋1⦌) :=
      (mk.mem_bdry _).mpr fun hsurj => by
        obtain ⟨t, ht⟩ := hsurj ⟨1, show 1 < d + 1 by omega⟩
        exact Nat.zero_ne_one (congrArg Fin.val ht)
    have hf : f₀.app (Opposite.op ⦋1⦌) ⟨(m2Edge0, _), Or.inr hmem⟩ =
        (u.app (Opposite.op ⦋1⦌) ⟨_, hmem⟩).1.app (Opposite.op ⦋1⦌)
          (m2Edge0, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := heval_bdry _ _ _ hmem _
    rw [hf]
    let v0 : ⦋0⦌ ⟶ ⦋d⦌ := SimplexCategory.const ⦋0⦌ ⦋d⦌ 0
    have hv0m : stdSimplex.objEquiv.{0}.symm v0 ∈ (boundary.{0} d).obj (Opposite.op ⦋0⦌) :=
      (mk.mem_bdry _).mpr fun hsurj => by
        obtain ⟨t, ht⟩ := hsurj ⟨1, show 1 < d + 1 by omega⟩
        exact Nat.zero_ne_one (congrArg Fin.val ht)
    have hnat := congrArg (fun z => z.1.app (Opposite.op ⦋1⦌)
        (m2Edge0, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      (NatTrans.naturality_apply u (SimplexCategory.σ 0).op ⟨stdSimplex.objEquiv.symm v0, hv0m⟩)
    have harg : (∂Δ[d] : SSet.{0}).map (SimplexCategory.σ 0).op
        ⟨stdSimplex.objEquiv.symm v0, hv0m⟩ =
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ 0), hmem⟩ :=
      Subtype.ext (stdSimplex.objEquiv.injective rfl)
    rw [harg] at hnat; rw [hnat]
    have hinv := (u.app (Opposite.op ⦋0⦌) ⟨stdSimplex.objEquiv.symm v0, hv0m⟩).2 (𝟙 ⦋0⦌)
      (⟨false, trivial⟩ : (some 0 : M2) ⟶ none) trivial
    rw [mk.nerve_inv_iff] at hinv
    have hinv' := Eq.mp (congrArg IsQuasiIso (homOfZeroSimplex_mk1
      (u.app (Opposite.op ⦋0⦌) ⟨stdSimplex.objEquiv.symm v0, hv0m⟩).1 (𝟙 ⦋0⦌)
      (⟨false, trivial⟩ : (some 0 : M2) ⟶ none))) hinv
    refine Eq.mp (congrArg IsQuasiIso ?_) hinv'
    exact congrArg (fun z => (u.app (Opposite.op ⦋0⦌)
      ⟨stdSimplex.objEquiv.symm v0, hv0m⟩).1.app (Opposite.op ⦋1⦌)
      ((m2Edge0, z) : (nerve M2 ⊗ Δ[0]) _⦋1⦌))
      (stdSimplex.objEquiv.{0}.injective (by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; exact Fin.ext ((Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).trans
            (Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).symm)))
  obtain ⟨f, hf_ext, hf_e0⟩ := m2_box_extend mk d f₀ hc2_iso he0_bdry
  -- Verify `f ∈ funInvSubcomplex WM2 E`!
  have hf_inv : f ∈ (funInvSubcomplex WM2 E).obj (Opposite.op ⦋d⦌) := by
    intro a X Y w _
    rw [mk.nerve_inv_iff, homOfZeroSimplex_mk1]
    let ca : (Δ[d]) _⦋1⦌ :=
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋d⦌ (a.toOrderHom 0))
    by_cases hd : d ≠ 0
    · have hcb : ca ∈ (boundary.{0} d).obj (Opposite.op ⦋1⦌) :=
        (mk.mem_bdry _).mpr fun hsurj => by
          by_cases ha0 : (a.toOrderHom 0).val = 0
          · obtain ⟨t, ht⟩ := hsurj ⟨1, show 1 < d + 1 by omega⟩
            have hv : (a.toOrderHom 0).val = 1 := congrArg Fin.val ht; omega
          · obtain ⟨t, ht⟩ := hsurj ⟨0, Nat.zero_lt_succ d⟩
            have hv : (a.toOrderHom 0).val = 0 := congrArg Fin.val ht; omega
      have h1 : f.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ w, ca) =
          (u.app (Opposite.op ⦋1⦌) ⟨ca, hcb⟩).1.app (Opposite.op ⦋1⦌)
            (ComposableArrows.mk₁ w, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :=
        (congrArg (fun k => k.app (Opposite.op ⦋1⦌) ⟨(ComposableArrows.mk₁ w, ca), Or.inr hcb⟩)
          hf_ext).trans (heval_bdry _ _ _ hcb _)
      rw [h1]
      have ham : stdSimplex.objEquiv.{0}.symm a ∈ (boundary.{0} d).obj (Opposite.op ⦋0⦌) :=
        (mk.mem_bdry _).mpr fun hsurj => by
          by_cases ha0 : (a.toOrderHom 0).val = 0
          · obtain ⟨t, ht⟩ := hsurj ⟨1, show 1 < d + 1 by omega⟩
            have hv : (a.toOrderHom t).val = 1 := congrArg Fin.val ht
            rw [show t = 0 from Fin.ext (Nat.lt_one_iff.mp t.isLt)] at hv; omega
          · obtain ⟨t, ht⟩ := hsurj ⟨0, Nat.zero_lt_succ d⟩
            have hv : (a.toOrderHom t).val = 0 := congrArg Fin.val ht
            rw [show t = 0 from Fin.ext (Nat.lt_one_iff.mp t.isLt)] at hv; omega
      have hnat := congrArg (fun z => z.1.app (Opposite.op ⦋1⦌)
          (ComposableArrows.mk₁ w, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        (NatTrans.naturality_apply u (SimplexCategory.σ 0).op ⟨stdSimplex.objEquiv.symm a, ham⟩)
      have harg : (boundary.{0} d : SSet.{0}).map (SimplexCategory.σ 0).op
          ⟨stdSimplex.objEquiv.symm a, ham⟩ = ⟨ca, hcb⟩ :=
        Subtype.ext (stdSimplex.objEquiv.{0}.injective (by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
          exact congrArg a.toOrderHom (Fin.ext (Nat.lt_one_iff.mp (Fin.isLt _)))))
      rw [harg] at hnat; rw [hnat]
      have hinv := (u.app (Opposite.op ⦋0⦌) ⟨stdSimplex.objEquiv.symm a, ham⟩).2 (𝟙 ⦋0⦌) w trivial
      rw [mk.nerve_inv_iff] at hinv
      have hinv' := Eq.mp (congrArg IsQuasiIso (homOfZeroSimplex_mk1
        (u.app (Opposite.op ⦋0⦌) ⟨stdSimplex.objEquiv.symm a, ham⟩).1 (𝟙 ⦋0⦌) w)) hinv
      refine Eq.mp (congrArg IsQuasiIso ?_) hinv'
      exact congrArg (fun z => (u.app (Opposite.op ⦋0⦌)
        ⟨stdSimplex.objEquiv.symm a, ham⟩).1.app (Opposite.op ⦋1⦌)
        ((ComposableArrows.mk₁ w, z) : (nerve M2 ⊗ Δ[0]) _⦋1⦌))
        (stdSimplex.objEquiv.{0}.injective (by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; exact Fin.ext ((Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).trans
            (Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).symm)))
    · -- `d = 0`: deduce ALL morphisms of `M2` from `C2` + `m2Edge0` by 2-out-of-3!
      have hd0 : d = 0 := Decidable.byContradiction hd
      subst hd0
      have hca : ca = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
        stdSimplex.objEquiv.{0}.injective (by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
          have := (a.toOrderHom 0).isLt; change _ < 1 at this; dsimp; omega)
      have hfc : f.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ w, ca) =
          f.app (Opposite.op ⦋1⦌)
            (ComposableArrows.mk₁ w, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) :=
        congrArg (fun z => f.app (Opposite.op ⦋1⦌) ((ComposableArrows.mk₁ w, z) :
          (nerve M2 ⊗ Δ[0]) _⦋1⦌)) hca
      rw [hfc]
      let c01 : (Δ[0]) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      let c02 : (Δ[0]) _⦋2⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
      let Q : ∀ {x y : M2} (g : x ⟶ y), Prop := fun g =>
        IsQuasiIso (f.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ g, c01))
      have h2of3 : ∀ {x y z : M2} (g₁ : x ⟶ y) (g₂ : y ⟶ z),
          (Q g₁ → Q g₂ → Q (g₁ ≫ g₂)) ∧
          (Q g₁ → Q (g₁ ≫ g₂) → Q g₂) ∧
          (Q g₂ → Q (g₁ ≫ g₂) → Q g₁) := fun g₁ g₂ => by
        let σ : E _⦋2⦌ := f.app (Opposite.op ⦋2⦌) (ComposableArrows.mk₂ g₁ g₂, c02)
        have hδ : ∀ (j : Fin 3) {p q : M2} (g : p ⟶ q),
            (nerve M2).δ j (ComposableArrows.mk₂ g₁ g₂) = ComposableArrows.mk₁ g →
            E.δ j σ = f.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ g, c01) := fun j {_ _} g hg =>
          (NatTrans.naturality_apply f (SimplexCategory.δ j).op
            ((ComposableArrows.mk₂ g₁ g₂, c02) : (nerve M2 ⊗ Δ[0]) _⦋2⦌)).symm.trans
            (congrArg (f.app (Opposite.op ⦋1⦌))
              (show ((nerve M2).δ j (ComposableArrows.mk₂ g₁ g₂), (Δ[0]).δ j c02) =
                  (ComposableArrows.mk₁ g, c01) from Prod.ext hg
                (stdSimplex.objEquiv.{0}.injective (by
                  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
                  exact Fin.ext ((Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).trans
            (Nat.lt_one_iff.mp (show _ < 1 from Fin.isLt _)).symm)))))
        have hd2 := hδ 2 g₁ (nerveM2_ext (fun i => by fin_cases i <;> rfl)
          (fun i k hik => by
            fin_cases i <;> fin_cases k
            · rfl
            · rfl
            · exact absurd hik (by simp)
            · rfl))
        have hd0 := hδ 0 g₂ (nerveM2_ext (fun i => by fin_cases i <;> rfl)
          (fun i k hik => by
            fin_cases i <;> fin_cases k
            · rfl
            · rfl
            · exact absurd hik (by simp)
            · rfl))
        have hd1 := hδ 1 (g₁ ≫ g₂) (nerveM2_ext (fun i => by fin_cases i <;> rfl)
          (fun i k hik => by
            fin_cases i <;> fin_cases k
            · change (false : Bool) = false; rfl
            · rfl
            · exact absurd hik (by simp)
            · change (false : Bool) = false; rfl))
        have ht := mk.qiso_2of3 σ
        rw [hd2, hd0, hd1] at ht; exact ht
      have hQc2 : ∀ (m n : ℕ) (g : (some m : M2) ⟶ some n), Q g := fun m n g => by
        have hm : ComposableArrows.mk₁ g ∈ nerveC2Sub.obj (Opposite.op ⦋1⦌) :=
          fun i => by fin_cases i <;> rfl
        have h1 : f.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ g, c01) =
            f₀.app (Opposite.op ⦋1⦌) ⟨(ComposableArrows.mk₁ g, c01), Or.inl hm⟩ :=
          congrArg (fun k => k.app (Opposite.op ⦋1⦌) ⟨(ComposableArrows.mk₁ g, c01), Or.inl hm⟩)
            hf_ext
        change IsQuasiIso (f.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ g, c01))
        rw [h1]; exact hc2_iso _ hm
      have hQe0 : Q (⟨false, trivial⟩ : (some 0 : M2) ⟶ none) := hf_e0
      have hQsn_pos : ∀ (m : ℕ) (hm : 0 < m) (b : Bool),
          Q (⟨b, trivial⟩ : (some m : M2) ⟶ none) := fun m hm b => by
        let g₁ : (some 0 : M2) ⟶ some m := ⟨b, Or.inl hm⟩
        let g₂ : (some m : M2) ⟶ none := ⟨b, trivial⟩
        have hc : g₁ ≫ g₂ = ⟨false, trivial⟩ := m2Hom_ext (z2Add_self b)
        exact (h2of3 g₁ g₂).2.1 (hQc2 0 m g₁) (hc.symm ▸ hQe0)
      have hQ0n : ∀ b : Bool, Q (⟨b, trivial⟩ : (some 0 : M2) ⟶ none) := fun b => by
        cases b
        · exact hQe0
        · let g₁ : (some 0 : M2) ⟶ some 1 := ⟨true, Or.inl Nat.zero_lt_one⟩
          let g₂ : (some 1 : M2) ⟶ none := ⟨false, trivial⟩
          have hc : g₁ ≫ g₂ = ⟨true, trivial⟩ := rfl
          exact hc ▸ (h2of3 g₁ g₂).1 (hQc2 0 1 g₁) (hQsn_pos 1 Nat.zero_lt_one false)
      match X, Y with
      | some m, some n => exact hQc2 m n w
      | none, some _ => exact False.elim w.valid
      | some 0, none =>
        have hw : w = ⟨w.bit, trivial⟩ := rfl
        exact hw ▸ hQ0n w.bit
      | some (m + 1), none =>
        have hw : w = ⟨w.bit, trivial⟩ := rfl
        exact hw ▸ hQsn_pos (m + 1) (Nat.succ_pos m) w.bit
      | none, none =>
        let g₁ : (some 0 : M2) ⟶ none := ⟨false, trivial⟩
        have hc : g₁ ≫ w = ⟨w.bit, trivial⟩ := m2Hom_ext (false_z2Add w.bit)
        exact (h2of3 g₁ w).2.1 hQe0 (hc.symm ▸ hQ0n w.bit)
  -- Package `w : Δ[d] ⟶ funInv WM2 E` via Yoneda!
  let w : Δ[d] ⟶ funInv WM2 E :=
    SSet.yonedaEquiv.symm (⟨f, hf_inv⟩ : (funInv WM2 E) _⦋d⦌)
  have hw_app : ∀ {n : SimplexCategoryᵒᵖ} (y : (Δ[d]).obj n),
      w.app n y = (funInv WM2 E).map (stdSimplex.objEquiv y).op ⟨f, hf_inv⟩ := fun y => by
    have hnat := NatTrans.naturality_apply w (stdSimplex.objEquiv.{0} y).op
      (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋d⦌))
    have hy : (Δ[d]).map (stdSimplex.objEquiv.{0} y).op
        (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋d⦌)) = y :=
      stdSimplex.objEquiv.{0}.injective (Category.comp_id (stdSimplex.objEquiv.{0} y))
    have htop : w.app (Opposite.op ⦋d⦌) (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋d⦌)) =
        (⟨f, hf_inv⟩ : (funInv WM2 E) _⦋d⦌) :=
      (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := funInv WM2 E) (n := ⦋d⦌))
        (⟨f, hf_inv⟩ : (funInv WM2 E) _⦋d⦌))
    exact (congrArg (w.app _) hy.symm).trans
      (hnat.trans (congrArg ((funInv WM2 E).map (stdSimplex.objEquiv.{0} y).op) htop))
  refine ⟨w, ?_, ?_⟩
  · apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext s
    apply Subtype.ext; apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext cz
    change ((w.app n s.1).1).app m cz = (u.app n s).1.app m cz
    rw [hw_app s.1]
    let y' : (Δ[d]).obj m := (stdSimplex.map (stdSimplex.objEquiv s.1)).app m cz.2
    have hy' : y' ∈ (∂Δ[d]).obj m := by
      have : y' = (Δ[d]).map (stdSimplex.objEquiv cz.2).op s.1 :=
        stdSimplex.objEquiv.injective rfl
      rw [this]; exact (∂Δ[d]).map (stdSimplex.objEquiv cz.2).op s.2
    have h1 : f.app m (cz.1, y') =
        (u.app m ⟨y', hy'⟩).1.app m (cz.1, stdSimplex.objEquiv.symm (𝟙 m.unop)) :=
      (congrArg (fun k => k.app m ⟨(cz.1, y'), Or.inr hy'⟩) hf_ext).trans
        (heval_bdry m cz.1 y' hy' _)
    refine h1.trans ?_
    have hnat := congrArg (fun z => z.1.app m (cz.1, stdSimplex.objEquiv.symm (𝟙 m.unop)))
      (NatTrans.naturality_apply u (stdSimplex.objEquiv cz.2).op s)
    have hs_eq : (∂Δ[d] : SSet.{0}).map (stdSimplex.objEquiv cz.2).op s = ⟨y', hy'⟩ :=
      Subtype.ext (stdSimplex.objEquiv.injective rfl)
    rw [hs_eq] at hnat; rw [hnat]
    change (u.app n s).1.app m (cz.1, _) = (u.app n s).1.app m (cz.1, cz.2)
    refine congrArg (fun z => (u.app n s).1.app m ((cz.1, z) : (nerve M2 ⊗ _).obj m)) ?_
    apply stdSimplex.objEquiv.{0}.injective
    exact Category.id_comp (stdSimplex.objEquiv.{0} cz.2)
  · apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext y
    apply Subtype.ext; apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext cz
    change ((w.app n y).1).app m ((nerveFunctor.map inclC2.toCatHom).app m cz.1, cz.2) =
      (v.app n y).1.app m cz
    rw [hw_app y]
    let y' : (Δ[d]).obj m := (stdSimplex.map (stdSimplex.objEquiv y)).app m cz.2
    let cM : (nerve M2).obj m := (nerveFunctor.map inclC2.toCatHom).app m cz.1
    have hcM : cM ∈ nerveC2Sub.obj m := fun _ => rfl
    have h1 : f.app m (cM, y') = vHom.app m (unliftC2 cM hcM, y') :=
      (congrArg (fun k => k.app m ⟨(cM, y'), Or.inl hcM⟩) hf_ext).trans (dif_pos hcM)
    have hunl : unliftC2 cM hcM = cz.1 := by
      induction m using Opposite.rec with | op k =>
      refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j g => ?_
      have hc2e : ∀ {p q : ℕ} (u₁ u₂ : (p : C2) ⟶ q), u₁.bit = u₂.bit → u₁ = u₂ := by
        rintro _ _ ⟨b₁, _⟩ ⟨b₂, _⟩ h; cases h; rfl
      exact hc2e _ _ (by
        change (cz.1.map g).bit = z2Add false (z2Add (cz.1.map g).bit false)
        cases (cz.1.map g).bit <;> rfl)
    refine h1.trans ((congrArg (fun z => vHom.app m ((z, y') : (nerve C2 ⊗ Δ[d]).obj m)) hunl).trans ?_)
    have hnat := congrArg (fun z => z.1.app m cz)
      (NatTrans.naturality_apply v (stdSimplex.objEquiv y).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)))
    have hy : (Δ[d]).map (stdSimplex.objEquiv y).op (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)) = y :=
      stdSimplex.objEquiv.{0}.injective (Category.comp_id (stdSimplex.objEquiv.{0} y))
    rw [hy] at hnat; exact hnat.symm

end M4B1

namespace M4B2
open M5 M12 M3 M4A M4B1
def sliceAt0 (X : SSet.{0}) (b : WalkingIso) : X ⟶ X ⊗ nerve WalkingIso where
  app n := TypeCat.ofHom fun x =>
    (x, (nerve WalkingIso).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ b))
  naturality {n₁ n₂} β := by
    apply congrArg TypeCat.ofHom; funext x
    refine Prod.ext rfl ?_
    exact (congrArg (fun f : n₂.unop ⟶ ⦋0⦌ =>
        (nerve WalkingIso).map f.op (show (nerve WalkingIso) _⦋0⦌ from ComposableArrows.mk₀ b))
      (show SimplexCategory.const n₂.unop ⦋0⦌ 0 = β.unop ≫ SimplexCategory.const n₁.unop ⦋0⦌ 0
        from rfl)).trans
      (Functor.map_comp_apply (nerve WalkingIso)
        (SimplexCategory.const n₁.unop ⦋0⦌ 0).op β (ComposableArrows.mk₀ b))

lemma to0_eq {n : SimplexCategory} (a b : n ⟶ ⦋0⦌) : a = b := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; apply Fin.ext
  have ha : (a.toOrderHom t).val < 1 := (a.toOrderHom t).isLt
  have hb : (b.toOrderHom t).val < 1 := (b.toOrderHom t).isLt
  omega

lemma to1_eq {n : SimplexCategory} (a b : ⦋1⦌ ⟶ n)
    (h0 : a.toOrderHom 0 = b.toOrderHom 0) (h1 : a.toOrderHom 1 = b.toOrderHom 1) : a = b := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
  rcases eq_or_ne t.val 0 with h | h
  · have ht : t = 0 := Fin.ext h; rw [ht]; exact h0
  · have ht : t = 1 := Fin.ext (show t.val = 1 by have ht2 : t.val < 2 := t.isLt; omega)
    rw [ht]; exact h1

lemma hom_to_d0_eq {n : SimplexCategoryᵒᵖ} (y₁ y₂ : (Δ[0]).obj n) : y₁ = y₂ :=
  stdSimplex.objEquiv.injective (to0_eq _ _)

lemma inverts_of_isIso_target {C D : Type} [SmallCategory C] [SmallCategory D]
    (W : MorphismProperty C) (F : C ⥤ D) (hD : ∀ ⦃a b : D⦄ (g : a ⟶ b), IsIso g) :
    InvertsMorphisms W (nerve D) (nerveFunctor.map F.toCatHom) := by
  intro X Y w _
  have hnat : F.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of D) =
      nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
        hoFunctor.map (nerveFunctor.map F.toCatHom) := by
    change (𝟭 Cat).map F.toCatHom ≫ _ = _ ≫ (nerveFunctor ⋙ hoFunctor).map F.toCatHom
    exact nerveFunctorCompHoFunctorIso.inv.naturality F.toCatHom
  have : IsIso (F.map w) := hD (F.map w)
  have hiso : IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of D)).toFunctor.map (F.map w)) :=
    Functor.map_isIso _ (F.map w)
  exact (congrArg (fun K : Cat.of C ⟶ hoFunctor.obj (nerve D) => IsIso (K.toFunctor.map w))
    hnat).to_iff.mp hiso

lemma d2_all_isIso ⦃a b : D2⦄ (g : a ⟶ b) : IsIso g :=
  ⟨⟨g, z2Add_self g, z2Add_self g⟩⟩

lemma isCategoricalEquiv_of_inv {A B : SSet.{0}} (f : A ⟶ B) (g : B ⟶ A)
    (hfg : f ≫ g = 𝟙 A) (hgf : g ≫ f = 𝟙 B) : IsCategoricalEquiv f := by
  intro Q _
  have hp1 : ssetPre g Q ≫ ssetPre f Q = 𝟙 (ssetFun A Q) :=
    NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun k =>
      (Category.assoc (f ▷ _) (g ▷ _) k).symm.trans
        ((congrArg (· ≫ k) ((MonoidalCategory.comp_whiskerRight f g _).symm.trans
          ((congrArg (· ▷ _) hfg).trans (MonoidalCategory.id_whiskerRight (X := A) _)))).trans
          (Category.id_comp k))))
  have hp2 : ssetPre f Q ≫ ssetPre g Q = 𝟙 (ssetFun B Q) :=
    NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun k =>
      (Category.assoc (g ▷ _) (f ▷ _) k).symm.trans
        ((congrArg (· ≫ k) ((MonoidalCategory.comp_whiskerRight g f _).symm.trans
          ((congrArg (· ▷ _) hgf).trans (MonoidalCategory.id_whiskerRight (X := B) _)))).trans
          (Category.id_comp k))))
  exact (Cat.equivOfIso
    { hom := hoFunctor.map (ssetPre f Q)
      inv := hoFunctor.map (ssetPre g Q)
      hom_inv_id := (hoFunctor.map_comp _ _).symm.trans
        ((congrArg hoFunctor.map hp2).trans (hoFunctor.map_id _))
      inv_hom_id := (hoFunctor.map_comp _ _).symm.trans
        ((congrArg hoFunctor.map hp1).trans (hoFunctor.map_id _)) }).isEquivalence_functor

lemma isCategoricalEquiv_comp {A B C : SSet.{0}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsCategoricalEquiv f) (hg : IsCategoricalEquiv g) :
    IsCategoricalEquiv (f ≫ g) := by
  intro Q _
  have hcomp : ssetPre (f ≫ g) Q = ssetPre g Q ≫ ssetPre f Q :=
    NatTrans.ext (funext fun n => congrArg TypeCat.ofHom (funext fun k =>
      (congrArg (· ≫ k) (MonoidalCategory.comp_whiskerRight f g _)).trans
        (Category.assoc _ _ k)))
  rw [hcomp]
  have hfc : (hoFunctor.map (ssetPre g Q ≫ ssetPre f Q)).toFunctor =
      (hoFunctor.map (ssetPre g Q)).toFunctor ⋙ (hoFunctor.map (ssetPre f Q)).toFunctor :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  rw [hfc]
  have := hg Q; have := hf Q
  infer_instance

lemma isCategoricalEquiv_of_retract_homotopy
    (hom_equiv : ∀ {A B : SSet.{0}} (φ : A ⟶ B) (ψ : B ⟶ A),
      ψ ≫ φ = 𝟙 B → ∀ (H : A ⊗ nerve WalkingIso ⟶ A),
      sliceAt0 A false ≫ H = φ ≫ ψ → sliceAt0 A true ≫ H = 𝟙 A →
      ∀ (Q : SSet.{0}), (hoFunctor.map (ssetPre φ Q)).toFunctor.IsEquivalence)
    {A B : SSet.{0}} (r : A ⟶ B) (j : B ⟶ A) (hrj : r ≫ j = 𝟙 A)
    (H : B ⊗ nerve WalkingIso ⟶ B)
    (hH0 : sliceAt0 B false ≫ H = 𝟙 B) (hH1 : sliceAt0 B true ≫ H = j ≫ r) :
    IsCategoricalEquiv r := by
  -- Flip `false ↔ true` on `WalkingIso` to get `H'` from `j ≫ r` to `𝟙 B`!
  let flipF : WalkingIso ⥤ WalkingIso := { obj := fun b => !b, map := fun _ => PUnit.unit }
  let H' : B ⊗ nerve WalkingIso ⟶ B := (𝟙 B ⊗ₘ nerveFunctor.map flipF.toCatHom) ≫ H
  have hflip : ∀ b : WalkingIso,
      sliceAt0 B b ≫ (𝟙 B ⊗ₘ nerveFunctor.map flipF.toCatHom) = sliceAt0 B (!b) := fun b => by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext x
    refine Prod.ext rfl ?_
    induction n using Opposite.rec with | op m =>
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun _ => { hom := PUnit.unit, inv := PUnit.unit }) (fun _ => rfl))
      (fun _ => rfl) (fun _ => rfl)
  have hH'0 : sliceAt0 B false ≫ H' = j ≫ r :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (hflip false)).trans hH1)
  have hH'1 : sliceAt0 B true ≫ H' = 𝟙 B :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (hflip true)).trans hH0)
  intro Q _
  have hjQ : (hoFunctor.map (ssetPre j Q)).toFunctor.IsEquivalence :=
    hom_equiv j r hrj H' hH'0 hH'1 Q
  have h1 : ssetPre j Q ≫ ssetPre r Q = 𝟙 (ssetFun A Q) :=
    NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun g =>
      (Category.assoc (r ▷ _) (j ▷ _) g).symm.trans
        ((congrArg (· ≫ g) ((MonoidalCategory.comp_whiskerRight r j _).symm.trans
          ((congrArg (· ▷ _) hrj).trans (MonoidalCategory.id_whiskerRight (X := A) _)))).trans
          (Category.id_comp g))))
  have hcomp : (hoFunctor.map (ssetPre j Q)).toFunctor ⋙
      (hoFunctor.map (ssetPre r Q)).toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor
      ((hoFunctor.map_comp _ _).symm.trans ((congrArg hoFunctor.map h1).trans (hoFunctor.map_id _)))
  have hcomp_eq : ((hoFunctor.map (ssetPre j Q)).toFunctor ⋙
      (hoFunctor.map (ssetPre r Q)).toFunctor).IsEquivalence := by
    rw [hcomp]; infer_instance
  exact Functor.isEquivalence_of_comp_left
    (hoFunctor.map (ssetPre j Q)).toFunctor (hoFunctor.map (ssetPre r Q)).toFunctor

/-- `localizationPrecomp (nerve retrM2) _ E : ssetFun (nerve D₂) E ⟶ funInv WM₂ E`
is a Joyal categorical equivalence for every quasi-category `E`! -/
lemma retrM2_isCategoricalEquiv
    (walk_ext : ∀ {A E : SSet.{0}} [Quasicategory E]
      (K₀ : A ⊗ (walkSub 0 : SSet.{0}) ⟶ E),
      (∀ a : A _⦋0⦌, IsQuasiIso (K₀.app (Opposite.op ⦋1⦌)
        (A.σ 0 a, ⟨altSimplex false 1, Subcomplex.mem_ofSimplex_obj _⟩))) →
      ∃ K : A ⊗ nerve WalkingIso ⟶ E, (𝟙 A ⊗ₘ (walkSub 0).ι) ≫ K = K₀)
    (nerve_inv_iff : ∀ {C : Type} [SmallCategory C] {E : SSet.{0}} [Quasicategory E]
      (φ : nerve C ⟶ E) {X Y : C} (w : X ⟶ Y),
      IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
        hoFunctor.map φ).toFunctor.map w) ↔
        IsQuasiIso (φ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ w)))
    (hom_equiv : ∀ {A B : SSet.{0}} (φ : A ⟶ B) (ψ : B ⟶ A),
      ψ ≫ φ = 𝟙 B → ∀ (H : A ⊗ nerve WalkingIso ⟶ A),
      sliceAt0 A false ≫ H = φ ≫ ψ → sliceAt0 A true ≫ H = 𝟙 A →
      ∀ (Q : SSet.{0}), (hoFunctor.map (ssetPre φ Q)).toFunctor.IsEquivalence)
    (E : SSet.{0}) [Quasicategory E]
    (hretr : InvertsMorphisms WM2 (nerve D2) (nerveFunctor.map retrM2.toCatHom)) :
    IsCategoricalEquiv (localizationPrecomp (nerveFunctor.map retrM2.toCatHom) hretr E) := by
  let rStar : ssetFun (nerve D2) E ⟶ funInv WM2 E :=
    localizationPrecomp (nerveFunctor.map retrM2.toCatHom) hretr E
  let jStar : funInv WM2 E ⟶ ssetFun (nerve D2) E :=
    (funInvSubcomplex WM2 E).ι ≫ ssetPre (nerveFunctor.map inclD2.toCatHom) E
  have hrj : rStar ≫ jStar = 𝟙 (ssetFun (nerve D2) E) := by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext g
    apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext cz
    change g.app m ((nerveFunctor.map retrM2.toCatHom).app m
      ((nerveFunctor.map inclD2.toCatHom).app m cz.1), cz.2) = g.app m cz
    have hcomp : (nerveFunctor.map retrM2.toCatHom).app m
        ((nerveFunctor.map inclD2.toCatHom).app m cz.1) = cz.1 := by
      change ((nerveFunctor.map inclD2.toCatHom ≫ nerveFunctor.map retrM2.toCatHom).app m) cz.1 = _
      rw [← nerveFunctor.map_comp]
      have : inclD2.toCatHom ≫ retrM2.toCatHom = 𝟙 (Cat.of D2) := rfl
      rw [this, nerveFunctor.map_id]; rfl
    exact congrArg (fun z => g.app m ((z, cz.2) : (nerve D2 ⊗ _).obj m)) hcomp
  -- Natural transformation `unitM2 : 𝟭 M2 ⟶ retrM2 ⋙ inclD2` as a functor `U : M2 × Fin 2 ⥤ M2`!
  let B := funInv WM2 E
  let mkNatSimplex : ∀ {k : ℕ} (c : (nerve M2) _⦋k⦌) (w : (nerve WalkingIso) _⦋k⦌),
      (∀ i j : Fin (k + 1), i ≤ j → w.obj i = true → w.obj j = true) →
      (nerve M2) _⦋k⦌ := fun {k} c w hmono =>
    { obj := fun i => if w.obj i then none else c.obj i
      map := fun {i j} f =>
        ⟨(c.map f).bit, by
          have hij : i ≤ j := leOfHom f
          by_cases hi : w.obj i = true
          · rw [if_pos hi, if_pos (hmono i j hij hi)]; exact trivial
          · rw [if_neg hi]
            by_cases hj : w.obj j = true
            · rw [if_pos hj]
              have : ∀ z : M2, m2Valid z none (c.map f).bit := fun z => by cases z <;> exact trivial
              exact this (c.obj i)
            · rw [if_neg hj]; exact (c.map f).valid⟩
      map_id := fun i => by
        change M2Hom.mk (c.map (𝟙 i)).bit _ = _; rw [c.map_id]; rfl
      map_comp := fun f g => by
        change M2Hom.mk (c.map (f ≫ g)).bit _ = M2Hom.mk (z2Add (c.map f).bit (c.map g).bit) _
        rw [c.map_comp]; rfl }
  have hw0_mono : ∀ {n : SimplexCategoryᵒᵖ} (w : (walkSub 0 : SSet.{0}).obj n)
      (i j : Fin (n.unop.len + 1)), i ≤ j → w.1.obj i = true → w.1.obj j = true := by
    intro n w i j hij hwi
    obtain ⟨α, hα⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ w.1).mp w.2
    have hi : ((α.toOrderHom i).val % 2 == 1) = true := by rw [← hα] at hwi; exact hwi
    have hle : (α.toOrderHom i).val ≤ (α.toOrderHom j).val := α.toOrderHom.monotone hij
    have hjlt : (α.toOrderHom j).val < 2 := (α.toOrderHom j).isLt
    have hj1 : (α.toOrderHom j).val = 1 := by
      have hilt : (α.toOrderHom i).val < 2 := (α.toOrderHom i).isLt
      have : (α.toOrderHom i).val ≠ 0 := fun e => by rw [e] at hi; exact Bool.false_ne_true hi
      omega
    rw [← hα]; change ((α.toOrderHom j).val % 2 == 1) = true; rw [hj1]; rfl
  let K₀ : (B ⊗ nerve M2) ⊗ (walkSub 0 : SSet.{0}) ⟶ E :=
    { app := fun n => TypeCat.ofHom fun s =>
        s.1.1.1.app n (mkNatSimplex s.1.2 s.2.1 (hw0_mono s.2),
          stdSimplex.objEquiv.symm (𝟙 n.unop))
      naturality := fun {n₁ n₂} β => by
        apply congrArg TypeCat.ofHom; funext s
        have hnat2 := NatTrans.naturality_apply s.1.1.1 β
          ((mkNatSimplex s.1.2 s.2.1 (hw0_mono s.2),
            stdSimplex.objEquiv.symm (𝟙 n₁.unop)) : (nerve M2 ⊗ _).obj n₁)
        refine Eq.trans ?_ hnat2
        refine congrArg (fun z => s.1.1.1.app n₂
          ((mkNatSimplex ((nerve M2).map β s.1.2) ((walkSub 0 : SSet.{0}).map β s.2).1
            (hw0_mono _), z) : (nerve M2 ⊗ _).obj n₂)) ?_
        apply stdSimplex.objEquiv.injective
        exact (Category.id_comp β.unop).trans (Category.comp_id β.unop).symm }
  have hK₀_iso : ∀ a : (B ⊗ nerve M2) _⦋0⦌,
      IsQuasiIso (K₀.app (Opposite.op ⦋1⦌)
        ((B ⊗ nerve M2).σ 0 a, ⟨altSimplex false 1, Subcomplex.mem_ofSimplex_obj _⟩)) := by
    intro a
    let x : M2 := a.2.obj 0
    let ux : x ⟶ none := ⟨false, by cases x <;> exact trivial⟩
    have hinv := a.1.2 (𝟙 ⦋0⦌) ux trivial
    rw [nerve_inv_iff] at hinv
    convert hinv using 1
    change a.1.1.app (Opposite.op ⦋1⦌) (_, _) = a.1.1.app (Opposite.op ⦋1⦌) (_, _)
    refine congrArg (a.1.1.app (Opposite.op ⦋1⦌)) (Prod.ext ?_ (hom_to_d0_eq _ _))
    refine CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl) fun i j f => ?_
    have hm2_eq : ∀ {u v u' v' : M2} (hu : u = u') (hv : v' = v) (p : u ⟶ v) (q : u' ⟶ v'),
        p.bit = q.bit → p = eqToHom hu ≫ q ≫ eqToHom hv := by
      rintro _ _ _ _ rfl rfl ⟨bp, _⟩ ⟨bq, _⟩ h; dsimp at h; subst h
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply hm2_eq
    have hb0 : (a.2.map (𝟙 (0 : Fin 1))).bit = false := by rw [a.2.map_id]; rfl
    have hij : i ≤ j := leOfHom f
    fin_cases i <;> fin_cases j
    · exact hb0
    · exact hb0
    · exact absurd hij (by simp)
    · exact hb0
  obtain ⟨K, hK⟩ := walk_ext K₀ hK₀_iso
  -- Helper: constant walk simplex at `b : Bool` is in `walkSub 0`!
  have hconst_mem : ∀ {n : SimplexCategoryᵒᵖ} (b : WalkingIso),
      (nerve WalkingIso).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ b) ∈
        (walkSub 0).obj n := fun {n} b => by
    rw [walkSub, Subcomplex.mem_ofSimplex_obj_iff]
    refine ⟨SimplexCategory.const n.unop ⦋1⦌ (if b then 1 else 0), ?_⟩
    induction n using Opposite.rec with | op m =>
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun _ => { hom := PUnit.unit, inv := PUnit.unit }) (fun _ => rfl))
      (fun _ => by cases b <;> rfl) (fun _ => rfl)
  -- Transpose `K : (B ⊗ nerve M2) ⊗ J ⟶ E` to `Hraw : B ⊗ J ⟶ ssetFun (nerve M2) E`!
  let J := nerve WalkingIso
  let Hraw : B ⊗ J ⟶ ssetFun (nerve M2) E :=
    { app := fun n => TypeCat.ofHom fun bj =>
        { app := fun m => TypeCat.ofHom fun cz =>
            let α : m.unop ⟶ n.unop := stdSimplex.objEquiv cz.2
            K.app m ((B.map α.op bj.1, cz.1), J.map α.op bj.2)
          naturality := fun {m₁ m₂} γ => by
            apply congrArg TypeCat.ofHom; funext cz
            let α : m₁.unop ⟶ n.unop := stdSimplex.objEquiv cz.2
            have hB := Functor.map_comp_apply B α.op γ bj.1
            have hJ := Functor.map_comp_apply J α.op γ bj.2
            refine Eq.trans ?_ (NatTrans.naturality_apply K γ
              (((B.map α.op bj.1, cz.1), J.map α.op bj.2) : ((B ⊗ nerve M2) ⊗ J).obj m₁))
            exact congrArg (K.app m₂) (Prod.ext (Prod.ext hB rfl) hJ) }
      naturality := fun {n₁ n₂} β => by
        apply congrArg TypeCat.ofHom; funext bj
        apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext cz
        let α : m.unop ⟶ n₂.unop := stdSimplex.objEquiv cz.2
        have hB := (Functor.map_comp_apply B β α.op bj.1).symm
        have hJ := (Functor.map_comp_apply J β α.op bj.2).symm
        exact congrArg (K.app m) (Prod.ext (Prod.ext hB rfl) hJ) }
  have hHraw_slice : ∀ (b : WalkingIso),
      sliceAt0 B b ≫ Hraw =
        if b then jStar ≫ rStar ≫ (funInvSubcomplex WM2 E).ι
        else (funInvSubcomplex WM2 E).ι := fun b => by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext g
    apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext cz
    let α : m.unop ⟶ n.unop := stdSimplex.objEquiv cz.2
    let wb : J.obj m := J.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ b)
    have hwb_eq : J.map α.op ((sliceAt0 B b).app n g).2 = wb :=
      (Functor.map_comp_apply J (SimplexCategory.const n.unop ⦋0⦌ 0).op α.op
        (show J _⦋0⦌ from ComposableArrows.mk₀ b)).symm.trans
        (congrArg (fun f : m.unop ⟶ ⦋0⦌ => J.map f.op (show J _⦋0⦌ from ComposableArrows.mk₀ b))
          (to0_eq _ _))
    have h0 : K.app m ((B.map α.op g, cz.1), J.map α.op ((sliceAt0 B b).app n g).2) =
        K.app m ((B.map α.op g, cz.1), wb) :=
      congrArg (fun z => K.app m (((B.map α.op g, cz.1), z) : ((B ⊗ nerve M2) ⊗ J).obj m)) hwb_eq
    have h1 : K.app m ((B.map α.op g, cz.1), wb) =
        K₀.app m ((B.map α.op g, cz.1), ⟨wb, hconst_mem b⟩) :=
      congrArg (fun k => k.app m ((B.map α.op g, cz.1), ⟨wb, hconst_mem b⟩)) hK
    refine h0.trans (h1.trans ?_)
    have h2 : (B.map α.op g).1.app m
        (mkNatSimplex cz.1 wb (hw0_mono ⟨wb, hconst_mem b⟩),
          stdSimplex.objEquiv.symm (𝟙 m.unop)) =
        g.1.app m (mkNatSimplex cz.1 wb (hw0_mono ⟨wb, hconst_mem b⟩), cz.2) := by
      change g.1.app m (_, _) = g.1.app m (_, cz.2)
      refine congrArg (fun z => g.1.app m ((_, z) : (nerve M2 ⊗ _).obj m)) ?_
      apply stdSimplex.objEquiv.injective
      exact Category.id_comp α
    refine h2.trans ?_
    have hm2_eq : ∀ {u v u' v' : M2} (hu : u = u') (hv : v' = v) (p : u ⟶ v) (q : u' ⟶ v'),
        p.bit = q.bit → p = eqToHom hu ≫ q ≫ eqToHom hv := by
      rintro _ _ _ _ rfl rfl ⟨bp, _⟩ ⟨bq, _⟩ h; dsimp at h; subst h
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    induction m using Opposite.rec with | op k =>
    cases b
    · refine congrArg (fun c => g.1.app (Opposite.op k)
        ((c, cz.2) : (nerve M2 ⊗ _).obj (Opposite.op k))) ?_
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => hm2_eq _ _ _ _ rfl
    · refine congrArg (fun c => g.1.app (Opposite.op k)
        ((c, cz.2) : (nerve M2 ⊗ _).obj (Opposite.op k))) ?_
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => hm2_eq _ _ _ _ rfl
  -- Lift `Hraw` to `H : B ⊗ J ⟶ B` (`funInv WM2 E`)!
  let H : B ⊗ J ⟶ B := Subcomplex.lift Hraw (fun n _ hσ v => by
    obtain ⟨bj, rfl⟩ := hσ
    let b : WalkingIso := bj.2.obj (v.toOrderHom 0)
    have hnat := (NatTrans.naturality_apply Hraw v.op bj).symm
    rw [hnat]
    have hbj : (B ⊗ J).map v.op bj = (sliceAt0 B b).app (Opposite.op ⦋0⦌) (B.map v.op bj.1) := by
      refine Prod.ext rfl ?_
      exact CategoryTheory.Functor.ext_of_iso
        (NatIso.ofComponents (fun _ => { hom := PUnit.unit, inv := PUnit.unit }) (fun _ => rfl))
        (fun i => by fin_cases i; rfl) (fun _ => rfl)
    rw [hbj]
    have hsl := congrArg (fun k => k.app (Opposite.op ⦋0⦌) (B.map v.op bj.1)) (hHraw_slice b)
    change InvertsMorphisms WM2 E (homOfZeroSimplex ((sliceAt0 B b ≫ Hraw).app _ _))
    rw [hsl]
    cases b
    · exact (B.map v.op bj.1).2 (𝟙 ⦋0⦌)
    · exact (rStar.app (Opposite.op ⦋0⦌) (jStar.app (Opposite.op ⦋0⦌) (B.map v.op bj.1))).2 (𝟙 ⦋0⦌))
  have hH0 : sliceAt0 B false ≫ H = 𝟙 B := by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext g; apply Subtype.ext
    exact congrArg (fun k => k.app n g) (hHraw_slice false)
  have hH1 : sliceAt0 B true ≫ H = jStar ≫ rStar := by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext g; apply Subtype.ext
    exact congrArg (fun k => k.app n g) (hHraw_slice true)
  exact isCategoricalEquiv_of_retract_homotopy hom_equiv rStar jStar hrj H hH0 hH1

/-! ### 2. Strict-isomorphism transfer of `IsInftyLocalization` -/

lemma isInftyLocalization_of_strictIso {C C' : Type} [SmallCategory C] [SmallCategory C']
    {W : MorphismProperty C} {W' : MorphismProperty C'}
    (F : C' ⥤ C) (G : C ⥤ C') (hFG : F ⋙ G = 𝟭 C') (hGF : G ⋙ F = 𝟭 C)
    (hW : ∀ ⦃X Y : C'⦄ (f : X ⟶ Y), W' f → W (F.map f))
    (hW' : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W' (G.map f))
    {L : SSet.{0}} [Quasicategory L] {γ : nerve C ⟶ L}
    (hloc : IsInftyLocalization W L γ) :
    IsInftyLocalization W' L (nerveFunctor.map F.toCatHom ≫ γ) := by
  obtain ⟨hγ, heq⟩ := hloc
  have hFnat : F.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) =
      nerveFunctorCompHoFunctorIso.inv.app (Cat.of C') ≫
        hoFunctor.map (nerveFunctor.map F.toCatHom) := by
    change (𝟭 Cat).map F.toCatHom ≫ _ = _ ≫ (nerveFunctor ⋙ hoFunctor).map F.toCatHom
    exact nerveFunctorCompHoFunctorIso.inv.naturality F.toCatHom
  have hGnat : G.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of C') =
      nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
        hoFunctor.map (nerveFunctor.map G.toCatHom) := by
    change (𝟭 Cat).map G.toCatHom ≫ _ = _ ≫ (nerveFunctor ⋙ hoFunctor).map G.toCatHom
    exact nerveFunctorCompHoFunctorIso.inv.naturality G.toCatHom
  have hinv_pre : ∀ {E : SSet.{0}} (g : nerve C ⟶ E), InvertsMorphisms W E g →
      InvertsMorphisms W' E (nerveFunctor.map F.toCatHom ≫ g) := fun {E} g hg _ _ w hw => by
    have hc : nerveFunctorCompHoFunctorIso.inv.app (Cat.of C') ≫
        hoFunctor.map (nerveFunctor.map F.toCatHom ≫ g) =
        F.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫ hoFunctor.map g :=
      (congrArg (_ ≫ ·) (hoFunctor.map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hFnat.symm).trans (Category.assoc _ _ _)))
    exact (congrArg (fun K : Cat.of C' ⟶ hoFunctor.obj E => IsIso (K.toFunctor.map w))
      hc).to_iff.mpr (hg (F.map w) (hW w hw))
  have hinv_pre' : ∀ {E : SSet.{0}} (g : nerve C' ⟶ E), InvertsMorphisms W' E g →
      InvertsMorphisms W E (nerveFunctor.map G.toCatHom ≫ g) := fun {E} g hg _ _ w hw => by
    have hc : nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
        hoFunctor.map (nerveFunctor.map G.toCatHom ≫ g) =
        G.toCatHom ≫ nerveFunctorCompHoFunctorIso.inv.app (Cat.of C') ≫ hoFunctor.map g :=
      (congrArg (_ ≫ ·) (hoFunctor.map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hGnat.symm).trans (Category.assoc _ _ _)))
    exact (congrArg (fun K : Cat.of C ⟶ hoFunctor.obj E => IsIso (K.toFunctor.map w))
      hc).to_iff.mpr (hg (G.map w) (hW' w hw))
  refine ⟨hinv_pre γ hγ, fun E _ => ?_⟩
  let isoHom : funInv W E ⟶ funInv W' E :=
    Subcomplex.lift ((funInvSubcomplex W E).ι ≫ ssetPre (nerveFunctor.map F.toCatHom) E)
      (fun n _ hσ v => by
        obtain ⟨τ, rfl⟩ := hσ
        have hev : homOfZeroSimplex ((ssetFun (nerve C') E).map v.op
            ((ssetPre (nerveFunctor.map F.toCatHom) E).app n τ.1)) =
            nerveFunctor.map F.toCatHom ≫ homOfZeroSimplex ((ssetFun (nerve C) E).map v.op τ.1) :=
          NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun _ => rfl))
        exact (congrArg (InvertsMorphisms W' E) hev).mpr (hinv_pre _ (τ.2 v)))
  let isoInv : funInv W' E ⟶ funInv W E :=
    Subcomplex.lift ((funInvSubcomplex W' E).ι ≫ ssetPre (nerveFunctor.map G.toCatHom) E)
      (fun n _ hσ v => by
        obtain ⟨τ, rfl⟩ := hσ
        have hev : homOfZeroSimplex ((ssetFun (nerve C) E).map v.op
            ((ssetPre (nerveFunctor.map G.toCatHom) E).app n τ.1)) =
            nerveFunctor.map G.toCatHom ≫ homOfZeroSimplex ((ssetFun (nerve C') E).map v.op τ.1) :=
          NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun _ => rfl))
        exact (congrArg (InvertsMorphisms W E) hev).mpr (hinv_pre' _ (τ.2 v)))
  have hFGn : nerveFunctor.map F.toCatHom ≫ nerveFunctor.map G.toCatHom = 𝟙 (nerve C') :=
    (nerveFunctor.map_comp _ _).symm.trans
      ((congrArg nerveFunctor.map (congrArg Functor.toCatHom hFG)).trans (nerveFunctor.map_id _))
  have hGFn : nerveFunctor.map G.toCatHom ≫ nerveFunctor.map F.toCatHom = 𝟙 (nerve C) :=
    (nerveFunctor.map_comp _ _).symm.trans
      ((congrArg nerveFunctor.map (congrArg Functor.toCatHom hGF)).trans (nerveFunctor.map_id _))
  have h1 : isoHom ≫ isoInv = 𝟙 (funInv W E) :=
    NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun τ => Subtype.ext
      ((Category.assoc (nerveFunctor.map G.toCatHom ▷ _)
        (nerveFunctor.map F.toCatHom ▷ _) τ.1).symm.trans
        ((congrArg (· ≫ τ.1) ((MonoidalCategory.comp_whiskerRight _ _ _).symm.trans
          ((congrArg (· ▷ _) hGFn).trans
            (MonoidalCategory.id_whiskerRight (X := nerve C) _)))).trans
          (Category.id_comp τ.1)))))
  have h2 : isoInv ≫ isoHom = 𝟙 (funInv W' E) :=
    NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun τ => Subtype.ext
      ((Category.assoc (nerveFunctor.map F.toCatHom ▷ _)
        (nerveFunctor.map G.toCatHom ▷ _) τ.1).symm.trans
        ((congrArg (· ≫ τ.1) ((MonoidalCategory.comp_whiskerRight _ _ _).symm.trans
          ((congrArg (· ▷ _) hFGn).trans
            (MonoidalCategory.id_whiskerRight (X := nerve C') _)))).trans
          (Category.id_comp τ.1)))))
  have hfac : ∀ hγ', localizationPrecomp (nerveFunctor.map F.toCatHom ≫ γ) hγ' E =
      localizationPrecomp γ hγ E ≫ isoHom := fun _ =>
    NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun τ => Subtype.ext
      ((congrArg (· ≫ τ) (MonoidalCategory.comp_whiskerRight _ _ _)).trans
        (Category.assoc _ _ τ))))
  exact (hfac _).symm ▸
    isCategoricalEquiv_comp (heq E) (isCategoricalEquiv_of_inv isoHom isoInv h1 h2)

/-! ### 3. `ssetFun (nerve D₂) (nerve D₂) ≅ nerve (D₂ ⥤ D₂)` and final contradiction! -/

lemma d2_eqToHom_conj {x y x' y' : D2} (hx : x = x') (hy : y' = y) (u : x' ⟶ y') :
    (show Bool from eqToHom hx ≫ u ≫ eqToHom hy) = (show Bool from u) := by
  subst hx hy; exact (false_z2Add _).trans (z2Add_false u)

lemma nerveD2_ext {m : SimplexCategoryᵒᵖ} {c₁ c₂ : (nerve D2).obj m}
    (h : ∀ {i j : Fin (m.unop.len + 1)} (f : i ⟶ j),
      (show Bool from c₁.map f) = (show Bool from c₂.map f)) : c₁ = c₂ := by
  induction m using Opposite.rec with | op km =>
  exact CategoryTheory.Functor.ext (fun i => by cases c₁.obj i; cases c₂.obj i; rfl)
    fun _ _ f => (h f).trans (d2_eqToHom_conj _ _ (c₂.map f)).symm

lemma endD2_ext {F G : D2 ⥤ D2}
    (h : ∀ b : Bool, (show Bool from F.map (show D2.star ⟶ D2.star from b)) =
      (show Bool from G.map (show D2.star ⟶ D2.star from b))) : F = G :=
  CategoryTheory.Functor.ext
    (fun d => by cases d; cases F.obj D2.star; cases G.obj D2.star; rfl)
    fun d₁ d₂ b => by
      cases d₁; cases d₂
      exact (h b).trans (d2_eqToHom_conj _ _ (G.map b)).symm

lemma nerveEndD2_ext {n : SimplexCategoryᵒᵖ} {c₁ c₂ : (nerve (D2 ⥤ D2)).obj n}
    (ho : ∀ (k : Fin (n.unop.len + 1)) (b : Bool),
      (show Bool from (c₁.obj k).map (show D2.star ⟶ D2.star from b)) =
      (show Bool from (c₂.obj k).map (show D2.star ⟶ D2.star from b)))
    (hm : ∀ {k₁ k₂ : Fin (n.unop.len + 1)} (f : k₁ ⟶ k₂),
      (show Bool from (c₁.map f).app D2.star) = (show Bool from (c₂.map f).app D2.star)) :
    c₁ = c₂ := by
  induction n using Opposite.rec with | op kn =>
  refine CategoryTheory.Functor.ext (fun k => endD2_ext (ho k)) fun _ _ f => ?_
  ext d; cases d
  have hb : ∀ {F₁ F₂ G₁ G₂ : D2 ⥤ D2} (h1 : F₁ = G₁) (h2 : G₂ = F₂) (η : G₁ ⟶ G₂),
      (show Bool from (eqToHom h1 ≫ η ≫ eqToHom h2).app D2.star) =
      (show Bool from η.app D2.star) := by
    rintro _ _ _ _ rfl rfl η
    exact (false_z2Add _).trans (z2Add_false (η.app D2.star))
  exact (hm f).trans (hb _ _ (c₂.map f)).symm

lemma z2Add_cancel_eq (a b c : Bool) (h : z2Add a c = z2Add c b) : a = b := by
  revert h; cases a <;> cases b <;> cases c <;> intro h <;> cases h <;> rfl

lemma z2Add_four (a b c d : Bool) :
    z2Add (z2Add a b) (z2Add c d) = z2Add (z2Add a c) (z2Add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def mkFunD2Simplex {n m : SimplexCategory} (c : (nerve (D2 ⥤ D2)).obj (Opposite.op n))
    (a : (nerve D2).obj (Opposite.op m)) (α : m ⟶ n) : (nerve D2).obj (Opposite.op m) where
  obj _ := D2.star
  map {i j} f :=
    z2Add ((c.obj (α.toOrderHom i)).map (a.map f))
      ((c.map (homOfLE (α.toOrderHom.monotone (leOfHom f)))).app D2.star)
  map_id i := by
    change z2Add ((c.obj (α.toOrderHom i)).map (a.map (𝟙 i)))
      ((c.map (𝟙 (α.toOrderHom i))).app D2.star) = false
    rw [a.map_id, (c.obj (α.toOrderHom i)).map_id, c.map_id]; rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f; have hjk : j ≤ k := leOfHom g
    have hfc : (show Bool from (c.obj (α.toOrderHom i)).map (a.map (f ≫ g))) =
        z2Add ((c.obj (α.toOrderHom i)).map (a.map f))
          ((c.obj (α.toOrderHom i)).map (a.map g)) := by
      rw [a.map_comp, (c.obj (α.toOrderHom i)).map_comp]; rfl
    have hnat : (show Bool from (c.obj (α.toOrderHom j)).map (a.map g)) =
        (show Bool from (c.obj (α.toOrderHom i)).map (a.map g)) :=
      (z2Add_cancel_eq _ _ _
        ((c.map (homOfLE (α.toOrderHom.monotone hij))).naturality (a.map g))).symm
    have hcc : (show Bool from
        (c.map (homOfLE (α.toOrderHom.monotone (le_trans hij hjk)))).app D2.star) =
        z2Add ((c.map (homOfLE (α.toOrderHom.monotone hij))).app D2.star)
          ((c.map (homOfLE (α.toOrderHom.monotone hjk))).app D2.star) := by
      have : homOfLE (α.toOrderHom.monotone (le_trans hij hjk)) =
        homOfLE (α.toOrderHom.monotone hij) ≫ homOfLE (α.toOrderHom.monotone hjk) := rfl
      rw [this, c.map_comp]; rfl
    exact (congrArg₂ z2Add hfc hcc).trans
      ((z2Add_four _ _ _ _).trans
        (congrArg (z2Add _) (congrArg (fun x => z2Add x _) hnat.symm)))

def funD2Inv : nerve (D2 ⥤ D2) ⟶ ssetFun (nerve D2) (nerve D2) where
  app _ := TypeCat.ofHom fun c =>
    { app := fun _ => TypeCat.ofHom fun as =>
        mkFunD2Simplex c as.1 (stdSimplex.objEquiv as.2)
      naturality := fun {_ _} _ =>
        congrArg TypeCat.ofHom (funext fun _ => nerveD2_ext fun _ => rfl) }
  naturality {_ _} _ :=
    congrArg TypeCat.ofHom (funext fun _ =>
      NatTrans.ext (funext fun _ =>
        congrArg TypeCat.ofHom (funext fun _ => nerveD2_ext fun _ => rfl)))

def edgeHom {k : ℕ} {i j : Fin (k + 1)} (hij : i ≤ j) : ⦋1⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t => if t.val = 0 then i else j
      monotone' := fun a b hab => by
        have : a.val ≤ b.val := hab
        dsimp only
        by_cases ha : a.val = 0
        · rw [if_pos ha]; by_cases hb : b.val = 0
          · rw [if_pos hb]
          · rw [if_neg hb]; exact hij
        · rw [if_neg ha, if_neg (show b.val ≠ 0 by omega)] }

def triHom {k : ℕ} {a b c : Fin (k + 1)} (hab : a ≤ b) (hbc : b ≤ c) : ⦋2⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t => if t.val = 0 then a else if t.val = 1 then b else c
      monotone' := fun u v huv => by
        have : u.val ≤ v.val := huv
        dsimp only
        by_cases hu0 : u.val = 0
        · rw [if_pos hu0]; by_cases hv0 : v.val = 0
          · rw [if_pos hv0]
          · rw [if_neg hv0]; by_cases hv1 : v.val = 1
            · rw [if_pos hv1]; exact hab
            · rw [if_neg hv1]; exact le_trans hab hbc
        · rw [if_neg hu0, if_neg (show v.val ≠ 0 by omega)]
          by_cases hu1 : u.val = 1
          · rw [if_pos hu1]; by_cases hv1 : v.val = 1
            · rw [if_pos hv1]
            · rw [if_neg hv1]; exact hbc
          · rw [if_neg hu1, if_neg (show v.val ≠ 1 by omega)] }

abbrev d2Mk1 (b : Bool) : (nerve D2) _⦋1⦌ :=
  ComposableArrows.mk₁ (show (D2.star : D2) ⟶ D2.star from b)

abbrev d2Mk2 (b₁ b₂ : Bool) : (nerve D2) _⦋2⦌ :=
  ComposableArrows.mk₂ (show (D2.star : D2) ⟶ D2.star from b₁)
    (show (D2.star : D2) ⟶ D2.star from b₂)

def d2EvalEdge {n : SimplexCategory} (g : nerve D2 ⊗ stdSimplex.obj n ⟶ nerve D2)
    (u : Bool) {p q : Fin (n.len + 1)} (hpq : p ≤ q) : Bool :=
  (g.app (Opposite.op ⦋1⦌) (d2Mk1 u, stdSimplex.objEquiv.symm (edgeHom hpq))).hom

lemma d2_tri_edge {n : SimplexCategory} (g : nerve D2 ⊗ stdSimplex.obj n ⟶ nerve D2)
    (u₁ u₂ : Bool) {a₁ a₂ a₃ : Fin (n.len + 1)} (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) :
    d2EvalEdge g (z2Add u₁ u₂) (le_trans h12 h23) =
      z2Add (d2EvalEdge g u₁ h12) (d2EvalEdge g u₂ h23) := by
  let s2 : (nerve D2 ⊗ stdSimplex.obj n) _⦋2⦌ :=
    (d2Mk2 u₁ u₂, stdSimplex.objEquiv.symm (triHom h12 h23))
  let τ := g.app (Opposite.op ⦋2⦌) s2
  have hδ : ∀ (j : Fin 3) (u : Bool) {p q : Fin (n.len + 1)} (hpq : p ≤ q),
      (show Bool from ((nerve D2).δ j (d2Mk2 u₁ u₂)).hom) = u →
      SimplexCategory.δ j ≫ triHom h12 h23 = edgeHom hpq →
      (show Bool from ((nerve D2).δ j τ).hom) = d2EvalEdge g u hpq :=
    fun j u {_ _} hpq hu he =>
      (congrArg (fun c : (nerve D2) _⦋1⦌ => (show Bool from c.hom))
        (NatTrans.naturality_apply g (SimplexCategory.δ j).op s2).symm).trans
        (congrArg (fun s => (show Bool from (g.app (Opposite.op ⦋1⦌) s).hom))
          (show ((nerve D2).δ j (d2Mk2 u₁ u₂),
              (stdSimplex.obj n).δ j (stdSimplex.objEquiv.symm (triHom h12 h23))) =
              (d2Mk1 u, stdSimplex.objEquiv.symm (edgeHom hpq)) from Prod.ext
            (nerveD2_ext fun {x y} f => by
              let dj := (nerve D2).δ j (d2Mk2 u₁ u₂)
              have hxy : x ≤ y := leOfHom f
              fin_cases x <;> fin_cases y
              · have hf : f = 𝟙 0 := Subsingleton.elim _ _
                exact (congrArg (fun k => (show Bool from dj.map k)) hf).trans (dj.map_id 0)
              · have hf : f = homOfLE (show (0 : Fin 2) ≤ 1 by simp) := Subsingleton.elim _ _
                exact (congrArg (fun k => (show Bool from dj.map k)) hf).trans hu
              · exact absurd hxy (by simp)
              · have hf : f = 𝟙 1 := Subsingleton.elim _ _
                exact (congrArg (fun k => (show Bool from dj.map k)) hf).trans (dj.map_id 1))
            (stdSimplex.objEquiv.injective he)))
  have h2 := hδ 2 u₁ h12 rfl (to1_eq _ _ rfl rfl)
  have h0 := hδ 0 u₂ h23 rfl (to1_eq _ _ rfl rfl)
  have h1 := hδ 1 (z2Add u₁ u₂) (le_trans h12 h23) rfl (to1_eq _ _ rfl rfl)
  have htc : (show Bool from ((nerve D2).δ 1 τ).hom) =
      z2Add ((nerve D2).δ 2 τ).hom ((nerve D2).δ 0 τ).hom := by
    change τ.map (homOfLE (show (0 : Fin 3) ≤ 2 by simp)) =
      τ.map (homOfLE (show (0 : Fin 3) ≤ 1 by simp)) ≫
        τ.map (homOfLE (show (1 : Fin 3) ≤ 2 by simp))
    rw [← τ.map_comp]; rfl
  exact h1.symm.trans (htc.trans (congrArg₂ z2Add h2 h0))

lemma d2EvalEdge_id {n : SimplexCategory} (g : nerve D2 ⊗ stdSimplex.obj n ⟶ nerve D2)
    (k : Fin (n.len + 1)) : d2EvalEdge g false (le_refl k) = false := by
  have he : ((d2Mk1 false, stdSimplex.objEquiv.symm (edgeHom (le_refl k))) :
      (nerve D2 ⊗ stdSimplex.obj n) _⦋1⦌) =
    (nerve D2 ⊗ stdSimplex.obj n).map (SimplexCategory.σ 0).op
      (ComposableArrows.mk₀ D2.star,
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n k)) :=
    Prod.ext (nerveD2_ext fun {x y} f => by
        have hxy : x ≤ y := leOfHom f
        fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by simp))
      (stdSimplex.objEquiv.injective (to1_eq _ _ rfl rfl))
  exact (congrArg (fun c : (nerve D2) _⦋1⦌ => (show Bool from c.hom))
    ((congrArg (g.app (Opposite.op ⦋1⦌)) he).trans
      (NatTrans.naturality_apply g (SimplexCategory.σ 0).op
        ((ComposableArrows.mk₀ D2.star,
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n k)) :
          (nerve D2 ⊗ stdSimplex.obj n) _⦋0⦌)))).trans
    ((g.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ D2.star,
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n k))).map_id 0)

def mkFunD2Nerve {n : SimplexCategory} (g : nerve D2 ⊗ stdSimplex.obj n ⟶ nerve D2) :
    (nerve (D2 ⥤ D2)).obj (Opposite.op n) where
  obj k :=
    { obj := fun _ => D2.star
      map := fun b => d2EvalEdge g b (le_refl k)
      map_id := fun _ => d2EvalEdge_id g k
      map_comp := fun b₁ b₂ => d2_tri_edge g b₁ b₂ (le_refl k) (le_refl k) }
  map {k₁ k₂} f :=
    { app := fun _ => d2EvalEdge g false (leOfHom f)
      naturality := fun _ _ b =>
        ((congrArg (fun x => d2EvalEdge g x (leOfHom f)) (z2Add_false b).symm).trans
          (d2_tri_edge g b false (le_refl k₁) (leOfHom f))).symm.trans
          ((congrArg (fun x => d2EvalEdge g x (leOfHom f)) (false_z2Add b).symm).trans
            (d2_tri_edge g false b (leOfHom f) (le_refl k₂))) }
  map_id k := by ext; exact d2EvalEdge_id g k
  map_comp f₁ f₂ := by ext; exact d2_tri_edge g false false (leOfHom f₁) (leOfHom f₂)

def funD2Hom : ssetFun (nerve D2) (nerve D2) ⟶ nerve (D2 ⥤ D2) where
  app n := TypeCat.ofHom (mkFunD2Nerve (n := n.unop))
  naturality {_ n₂} β := by
    apply congrArg TypeCat.ofHom; funext g
    have hedge : ∀ {k₁ k₂ : Fin (n₂.unop.len + 1)} (hk : k₁ ≤ k₂),
        edgeHom hk ≫ β.unop = edgeHom (β.unop.toOrderHom.monotone hk) :=
      fun _ => to1_eq _ _ rfl rfl
    exact nerveEndD2_ext
      (fun k b => congrArg (fun y => (show Bool from (g.app (Opposite.op ⦋1⦌)
        ((d2Mk1 b, y) : (nerve D2 ⊗ _).obj _)).hom))
        (stdSimplex.objEquiv.injective (hedge (le_refl k))))
      (fun f => congrArg (fun y => (show Bool from (g.app (Opposite.op ⦋1⦌)
        ((d2Mk1 false, y) : (nerve D2 ⊗ _).obj _)).hom))
        (stdSimplex.objEquiv.injective (hedge (leOfHom f))))

def isoFunD2 : ssetFun (nerve D2) (nerve D2) ≅ nerve (D2 ⥤ D2) where
  hom := funD2Hom
  inv := funD2Inv
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext g
    apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext as
    refine nerveD2_ext fun {i j} f => ?_
    have hij : i ≤ j := leOfHom f
    let α := (stdSimplex.objEquiv as.2).toOrderHom
    let b : Bool := as.1.map f
    have hpull := (NatTrans.naturality_apply g (edgeHom hij).op as).symm
    have harg : (nerve D2 ⊗ stdSimplex.obj n.unop).map (edgeHom hij).op as =
        (d2Mk1 b, stdSimplex.objEquiv.symm (edgeHom (α.monotone hij))) :=
      Prod.ext (nerveD2_ext fun {x y} k => by
          let da := (nerve D2).map (edgeHom hij).op as.1
          have hxy : x ≤ y := leOfHom k
          fin_cases x <;> fin_cases y
          · have hk : k = 𝟙 0 := Subsingleton.elim _ _
            exact (congrArg (fun t => (show Bool from da.map t)) hk).trans (da.map_id 0)
          · have hk : k = homOfLE (show (0 : Fin 2) ≤ 1 by simp) := Subsingleton.elim _ _
            exact (congrArg (fun t => (show Bool from da.map t)) hk).trans
              (congrArg (fun t => (show Bool from as.1.map t)) (Subsingleton.elim _ f))
          · exact absurd hxy (by simp)
          · have hk : k = 𝟙 1 := Subsingleton.elim _ _
            exact (congrArg (fun t => (show Bool from da.map t)) hk).trans (da.map_id 1))
        (stdSimplex.objEquiv.injective (to1_eq _ _ rfl rfl))
    rw [harg] at hpull
    have hdec := d2_tri_edge g b false (le_refl (α i)) (α.monotone hij)
    rw [z2Add_false] at hdec
    exact hdec.symm.trans (congrArg (fun c : (nerve D2) _⦋1⦌ => (show Bool from c.hom)) hpull).symm
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext c
    refine nerveEndD2_ext (fun k b => ?_) (fun {k₁ _} f => ?_)
    · change z2Add ((c.obj k).map b) ((c.map (𝟙 k)).app D2.star) = (c.obj k).map b
      rw [c.map_id]; exact z2Add_false _
    · have hk : homOfLE (leOfHom f) = f := Subsingleton.elim _ _
      change z2Add ((c.obj k₁).map (𝟙 D2.star)) ((c.map (homOfLE (leOfHom f))).app D2.star) =
        (c.map f).app D2.star
      rw [(c.obj k₁).map_id]
      exact (false_z2Add _).trans (congrArg (fun t => (c.map t).app D2.star) hk)

/-- Evaluation of a functor `hoFunctor.obj (ssetFun (nerve C₁) (nerve C₂)) ⥤ (C₁ ⥤ C₂)` for
groupoids / categories: even simpler, directly define a functor
`evalHoFun : hoFunctor.obj (ssetFun (nerve C₁) (nerve C₂)) ⥤ (C₁ ⥤ C₂)` using
`nerveFunctorCompHoFunctorIso`! -/
lemma nerve_mk2_tri {C : Type} [SmallCategory C] (τ : (nerve C) _⦋2⦌) (e2 e0 e1 : (nerve C) _⦋1⦌)
    (h2 : e2 = (nerve C).δ 2 τ) (h0 : e0 = (nerve C).δ 0 τ) (h1 : e1 = (nerve C).δ 1 τ)
    (oa ob oc : C) (ha2 : oa = e2.obj 0) (h2b : e2.obj 1 = ob)
    (hb0 : ob = e0.obj 0) (h0c : e0.obj 1 = oc)
    (ha1 : oa = e1.obj 0) (h1c : e1.obj 1 = oc) :
    (eqToHom ha2 ≫ e2.hom ≫ eqToHom h2b) ≫ (eqToHom hb0 ≫ e0.hom ≫ eqToHom h0c) =
      eqToHom ha1 ≫ e1.hom ≫ eqToHom h1c := by
  subst h2 h0 h1
  have ea : oa = τ.obj 0 := ha2
  have eb : ob = τ.obj 1 := h2b.symm
  have ec : oc = τ.obj 2 := h0c.symm
  subst ea eb ec
  have htr : ∀ {x y : C} (u : x ⟶ y) (p : x = x) (q : y = y),
      eqToHom p ≫ u ≫ eqToHom q = u := fun u _ _ =>
    (Category.id_comp _).trans (Category.comp_id u)
  exact ((congrArg₂ CategoryStruct.comp (htr _ _ _) (htr _ _ _)).trans
    (τ.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by simp))
      (homOfLE (show (1 : Fin 3) ≤ 2 by simp))).symm).trans (htr _ _ _).symm

lemma nerve_mk1_eq {C : Type} [SmallCategory C] {x y : C} (e : (nerve C) _⦋1⦌) (f : x ⟶ y)
    (h0 : e.obj 0 = x) (h1 : e.obj 1 = y) (hf : e.hom = eqToHom h0 ≫ f ≫ eqToHom h1.symm) :
    e = ComposableArrows.mk₁ f := ComposableArrows.ext₁ h0 h1 hf

noncomputable def evalHoFun (C₁ C₂ : Type) [SmallCategory C₁] [SmallCategory C₂] :
    (hoFunctor.obj (ssetFun (nerve C₁) (nerve C₂)) : Type) ⥤ (C₁ ⥤ C₂) := by
  let X := ssetFun (nerve C₁) (nerve C₂)
  let pt0 : (Δ[0]) _⦋0⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
  let pt1 : (Δ[0]) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  let pt2 : (Δ[0]) _⦋2⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
  have hd2_mk2 : ∀ {x y z : C₁} (f : x ⟶ y) (g : y ⟶ z),
      (nerve C₁).δ 2 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ f :=
    fun f _ => ComposableArrows.ext₁ rfl rfl ((Category.comp_id f).symm.trans (Category.id_comp _).symm)
  have hd0_mk2 : ∀ {x y z : C₁} (f : x ⟶ y) (g : y ⟶ z),
      (nerve C₁).δ 0 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ g :=
    fun _ g => ComposableArrows.ext₁ rfl rfl ((Category.comp_id g).symm.trans (Category.id_comp _).symm)
  have hd1_mk2 : ∀ {x y z : C₁} (f : x ⟶ y) (g : y ⟶ z),
      (nerve C₁).δ 1 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ (f ≫ g) :=
    fun f g => ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id (f ≫ g)).symm.trans (Category.id_comp _).symm)
  have hobj_src : ∀ (u : X _⦋0⦌) {x y : C₁} (f : x ⟶ y),
      (u.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ x, pt0)).obj 0 =
        (u.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, pt1)).obj 0 := fun u {x _} f =>
    (congrArg (fun p => (u.app (Opposite.op ⦋0⦌) p).obj 0)
      (Prod.ext (show (nerve C₁).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ x from
          ComposableArrows.ext₀ rfl) (hom_to_d0_eq _ _))).symm.trans
      (congrArg (fun c => c.obj 0) (NatTrans.naturality_apply u (SimplexCategory.δ 1).op
        ((ComposableArrows.mk₁ f, pt1) : (nerve C₁ ⊗ Δ[0]) _⦋1⦌)))
  have hobj_tgt : ∀ (u : X _⦋0⦌) {x y : C₁} (f : x ⟶ y),
      (u.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, pt1)).obj 1 =
        (u.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ y, pt0)).obj 0 := fun u {_ y} f =>
    (congrArg (fun c => c.obj 0) (NatTrans.naturality_apply u (SimplexCategory.δ 0).op
      ((ComposableArrows.mk₁ f, pt1) : (nerve C₁ ⊗ Δ[0]) _⦋1⦌)).symm).trans
      (congrArg (fun p => (u.app (Opposite.op ⦋0⦌) p).obj 0)
        (show ((nerve C₁).δ 0 (ComposableArrows.mk₁ f), (Δ[0]).δ 0 pt1) =
          (ComposableArrows.mk₀ y, pt0) from
          Prod.ext (ComposableArrows.ext₀ rfl) (hom_to_d0_eq _ _)))
  let dF : X _⦋0⦌ → (C₁ ⥤ C₂) := fun u =>
    { obj := fun x => (u.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ x, pt0)).obj 0
      map := fun f =>
        eqToHom (hobj_src u f) ≫
          (u.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, pt1)).hom ≫ eqToHom (hobj_tgt u f)
      map_id := fun x => by
        have hn := NatTrans.naturality_apply u (SimplexCategory.σ 0).op
          ((ComposableArrows.mk₀ x, pt0) : (nerve C₁ ⊗ Δ[0]) _⦋0⦌)
        have ha : (nerve C₁ ⊗ Δ[0]).map (SimplexCategory.σ 0).op (ComposableArrows.mk₀ x, pt0) =
            (ComposableArrows.mk₁ (𝟙 x), pt1) :=
          Prod.ext (ComposableArrows.ext₁ rfl rfl
            ((Category.comp_id (𝟙 x)).symm.trans (Category.id_comp _).symm)) (hom_to_d0_eq _ _)
        rw [ha] at hn
        have hgen : ∀ (e : (nerve C₂) _⦋1⦌) (c : (nerve C₂) _⦋0⦌), e = (nerve C₂).σ 0 c →
            ∀ (h0 : c.obj 0 = e.obj 0) (h1 : e.obj 1 = c.obj 0),
            eqToHom h0 ≫ e.hom ≫ eqToHom h1 = 𝟙 (c.obj 0) := by
          rintro _ c rfl _ _
          change eqToHom rfl ≫ c.map (𝟙 0) ≫ eqToHom rfl = 𝟙 (c.obj 0)
          rw [c.map_id, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hgen _ _ hn _ _
      map_comp := fun f g => by
        let τ := u.app (Opposite.op ⦋2⦌) (ComposableArrows.mk₂ f g, pt2)
        have hδ : ∀ (j : Fin 3) {a b : C₁} (k : a ⟶ b),
            (nerve C₁).δ j (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ k →
            (nerve C₂).δ j τ = u.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ k, pt1) :=
          fun j {_ _} k hk =>
            (NatTrans.naturality_apply u (SimplexCategory.δ j).op
              ((ComposableArrows.mk₂ f g, pt2) : (nerve C₁ ⊗ Δ[0]) _⦋2⦌)).symm.trans
              (congrArg (u.app (Opposite.op ⦋1⦌))
                (show ((nerve C₁).δ j (ComposableArrows.mk₂ f g), (Δ[0]).δ j pt2) =
                  (ComposableArrows.mk₁ k, pt1) from Prod.ext hk (hom_to_d0_eq _ _)))
        exact (nerve_mk2_tri τ _ _ _ (hδ 2 f (hd2_mk2 f g)).symm
          (hδ 0 g (hd0_mk2 f g)).symm (hδ 1 (f ≫ g) (hd1_mk2 f g)).symm
          _ _ _ _ _ _ _ _ _).symm }
  let id1 : (Δ[1]) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hd_id1 : ∀ (j : Fin 2), (Δ[1]).δ j id1 =
      stdSimplex.objEquiv.symm (SimplexCategory.δ j) := fun j =>
    stdSimplex.objEquiv.injective (Category.comp_id (SimplexCategory.δ j))
  have hXδ_app : ∀ (j : Fin 2) (H : X _⦋1⦌) (x : C₁),
      ((X.δ j H).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ x, pt0)) =
        H.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ x,
          stdSimplex.objEquiv.symm (SimplexCategory.δ j)) := fun j H x =>
    congrArg (fun z => H.app (Opposite.op ⦋0⦌) ((ComposableArrows.mk₀ x, z) :
      (nerve C₁ ⊗ Δ[1]) _⦋0⦌))
      (stdSimplex.objEquiv.injective (by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; fin_cases t; rfl))
  let dNat : ∀ {u v : X _⦋0⦌} (H : X _⦋1⦌), X.δ 1 H = u → X.δ 0 H = v → (dF u ⟶ dF v) :=
    fun {u v} H hu hv =>
      { app := fun x =>
          let e := H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 x), id1)
          have h0 : (dF u).obj x = e.obj 0 := by
            change (u.app _ _).obj 0 = e.obj 0; rw [← hu, hXδ_app 1 H x]
            exact (congrArg (fun p => (H.app (Opposite.op ⦋0⦌) p).obj 0)
              (Prod.ext (show (nerve C₁).δ 1 (ComposableArrows.mk₁ (𝟙 x)) = ComposableArrows.mk₀ x
                  from ComposableArrows.ext₀ rfl) (hd_id1 1))).symm.trans
              (congrArg (fun c => c.obj 0) (NatTrans.naturality_apply H (SimplexCategory.δ 1).op
                ((ComposableArrows.mk₁ (𝟙 x), id1) : (nerve C₁ ⊗ Δ[1]) _⦋1⦌)))
          have h1 : e.obj 1 = (dF v).obj x := by
            change e.obj 1 = (v.app _ _).obj 0; rw [← hv, hXδ_app 0 H x]
            exact (congrArg (fun c => c.obj 0) (NatTrans.naturality_apply H (SimplexCategory.δ 0).op
              ((ComposableArrows.mk₁ (𝟙 x), id1) : (nerve C₁ ⊗ Δ[1]) _⦋1⦌)).symm).trans
              (congrArg (fun p => (H.app (Opposite.op ⦋0⦌) p).obj 0)
                (show ((nerve C₁).δ 0 (ComposableArrows.mk₁ (𝟙 x)), (Δ[1]).δ 0 id1) =
                  (ComposableArrows.mk₀ x, stdSimplex.objEquiv.symm (SimplexCategory.δ 0)) from
                  Prod.ext (ComposableArrows.ext₀ rfl) (hd_id1 0)))
          eqToHom h0 ≫ e.hom ≫ eqToHom h1
        naturality := fun {x y} f => by
          let τL := H.app (Opposite.op ⦋2⦌) (ComposableArrows.mk₂ f (𝟙 y),
            stdSimplex.objEquiv.symm (triHom (le_refl 0) (show (0 : Fin 2) ≤ 1 by simp)))
          let τU := H.app (Opposite.op ⦋2⦌) (ComposableArrows.mk₂ (𝟙 x) f,
            stdSimplex.objEquiv.symm (triHom (show (0 : Fin 2) ≤ 1 by simp) (le_refl 1)))
          have hgen2 : ∀ (s : (nerve C₁ ⊗ Δ[1]) _⦋2⦌) (j : Fin 3) {a b : C₁} (k : a ⟶ b)
              (α : ⦋1⦌ ⟶ ⦋1⦌),
              (nerve C₁).δ j s.1 = ComposableArrows.mk₁ k →
              SimplexCategory.δ j ≫ stdSimplex.objEquiv s.2 = α →
              (nerve C₂).δ j (H.app (Opposite.op ⦋2⦌) s) =
                H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ k, stdSimplex.objEquiv.symm α) :=
            fun s j {_ _} k α hk hα =>
              (NatTrans.naturality_apply H (SimplexCategory.δ j).op s).symm.trans
                (congrArg (H.app (Opposite.op ⦋1⦌))
                  (show ((nerve C₁).δ j s.1, (Δ[1]).δ j s.2) =
                    (ComposableArrows.mk₁ k, stdSimplex.objEquiv.symm α) from
                    Prod.ext hk (stdSimplex.objEquiv.injective hα)))
          have hL2 : (nerve C₂).δ 2 τL = u.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, pt1) := by
            rw [← hu]; exact (hgen2 _ 2 f (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
              (hd2_mk2 f (𝟙 y)) (to1_eq _ _ rfl rfl)).trans
              (congrArg (fun z => H.app (Opposite.op ⦋1⦌) ((ComposableArrows.mk₁ f, z) :
                (nerve C₁ ⊗ Δ[1]) _⦋1⦌)) (stdSimplex.objEquiv.injective (to1_eq _ _ rfl rfl)))
          have hL0 : (nerve C₂).δ 0 τL = H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 y), id1) :=
            hgen2 _ 0 (𝟙 y) (𝟙 ⦋1⦌) (hd0_mk2 f (𝟙 y)) (to1_eq _ _ rfl rfl)
          have hL1 : (nerve C₂).δ 1 τL = H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, id1) :=
            hgen2 _ 1 f (𝟙 ⦋1⦌)
              ((hd1_mk2 f (𝟙 y)).trans (congrArg ComposableArrows.mk₁ (Category.comp_id f)))
              (to1_eq _ _ rfl rfl)
          have hU2 : (nerve C₂).δ 2 τU = H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 x), id1) :=
            hgen2 _ 2 (𝟙 x) (𝟙 ⦋1⦌) (hd2_mk2 (𝟙 x) f) (to1_eq _ _ rfl rfl)
          have hU0 : (nerve C₂).δ 0 τU = v.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, pt1) := by
            rw [← hv]; exact (hgen2 _ 0 f (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
              (hd0_mk2 (𝟙 x) f) (to1_eq _ _ rfl rfl)).trans
              (congrArg (fun z => H.app (Opposite.op ⦋1⦌) ((ComposableArrows.mk₁ f, z) :
                (nerve C₁ ⊗ Δ[1]) _⦋1⦌)) (stdSimplex.objEquiv.injective (to1_eq _ _ rfl rfl)))
          have hU1 : (nerve C₂).δ 1 τU = H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, id1) :=
            hgen2 _ 1 f (𝟙 ⦋1⦌)
              ((hd1_mk2 (𝟙 x) f).trans (congrArg ComposableArrows.mk₁ (Category.id_comp f)))
              (to1_eq _ _ rfl rfl)
          have h1x : (dF u).obj x = (H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, id1)).obj 0 :=
            (hobj_src u f).trans ((congrArg (fun c => c.obj 0) hL2.symm).trans
              (congrArg (fun c => c.obj 0) hL1))
          have h1y : (H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f, id1)).obj 1 = (dF v).obj y :=
            ((congrArg (fun c => c.obj 1) hU1.symm).trans
              (congrArg (fun c => c.obj 1) hU0)).trans (hobj_tgt v f)
          exact (nerve_mk2_tri τL _ _ _ hL2.symm hL0.symm hL1.symm _ _ _
              (hobj_src u f) _ _ _ h1x h1y).trans
            (nerve_mk2_tri τU _ _ _ hU2.symm hU0.symm hU1.symm _ _ _
              _ _ _ (hobj_tgt v f) h1x h1y).symm }
  let preF : Paths (OneTruncation₂ ((truncation 2).obj X)) ⥤ (C₁ ⥤ C₂) :=
    Paths.lift { obj := dF, map := fun e => dNat e.edge e.src_eq e.tgt_eq }
  let reflF : Cat.FreeRefl (OneTruncation₂ ((truncation 2).obj X)) ⥤ (C₁ ⥤ C₂) :=
    CategoryTheory.Quotient.lift (Cat.FreeReflRel _) preF (fun u _ _ _ r => by
      cases r
      have h1 : preF.map (Quiver.Hom.toPath (Truncated.Edge.id (X := (truncation 2).obj X) u)) =
          dNat (X.σ 0 u)
            (Truncated.Edge.id (X := (truncation 2).obj X) u).src_eq
            (Truncated.Edge.id (X := (truncation 2).obj X) u).tgt_eq :=
        Category.id_comp _
      refine (h1.trans ?_).trans (preF.map_id u).symm; ext x
      have he : u.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 x),
          (stdSimplex.map (SimplexCategory.σ 0)).app (Opposite.op ⦋1⦌) id1) =
          u.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 x), pt1) :=
        congrArg (fun z => u.app (Opposite.op ⦋1⦌) ((ComposableArrows.mk₁ (𝟙 x), z) :
          (nerve C₁ ⊗ Δ[0]) _⦋1⦌)) (hom_to_d0_eq _ _)
      have hgen : ∀ (e₁ e₂ : (nerve C₂) _⦋1⦌), e₁ = e₂ → ∀ (o : C₂)
          (a₁ : o = e₁.obj 0) (b₁ : e₁.obj 1 = o) (a₂ : o = e₂.obj 0) (b₂ : e₂.obj 1 = o),
          eqToHom a₁ ≫ e₁.hom ≫ eqToHom b₁ = eqToHom a₂ ≫ e₂.hom ≫ eqToHom b₂ := by
        rintro _ _ rfl _ _ _ _ _; rfl
      exact (hgen _ _ he _ _ _ _ _).trans ((dF u).map_id x))
  exact CategoryTheory.Quotient.lift (OneTruncation₂.HoRel₂ ((truncation 2).obj X)) reflF
    (fun _ _ _ _ r => by
      cases r with
      | @of_compStruct _ _ _ f g h hcomp =>
      obtain ⟨S, hS2, hS0, hS1⟩ := hcomp
      have hlift : ∀ {a b} (e : Truncated.Edge (X := (truncation 2).obj X) a b),
          reflF.map ((Cat.FreeRefl.quotientFunctor _).map (Quiver.Hom.toPath e)) =
            dNat e.edge e.src_eq e.tgt_eq := fun _ => Category.id_comp _
      change reflF.map ((Cat.FreeRefl.quotientFunctor _).map (Quiver.Hom.toPath f) ≫
        (Cat.FreeRefl.quotientFunctor _).map (Quiver.Hom.toPath g)) =
        reflF.map ((Cat.FreeRefl.quotientFunctor _).map (Quiver.Hom.toPath h))
      rw [reflF.map_comp, hlift, hlift, hlift]
      ext x
      let τ := S.app (Opposite.op ⦋2⦌) (ComposableArrows.mk₂ (𝟙 x) (𝟙 x),
        stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      have hδ : ∀ (j : Fin 3) (H : X _⦋1⦌), X.δ j S = H →
          (nerve C₂).δ j τ = H.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 x), id1) :=
        fun j H hH => by
          rw [← hH]
          have hcj : (nerve C₁).δ j (ComposableArrows.mk₂ (𝟙 x) (𝟙 x)) =
              ComposableArrows.mk₁ (𝟙 x) := by
            fin_cases j
            · exact hd0_mk2 (𝟙 x) (𝟙 x)
            · exact (hd1_mk2 (𝟙 x) (𝟙 x)).trans
                (congrArg ComposableArrows.mk₁ (Category.id_comp (𝟙 x)))
            · exact hd2_mk2 (𝟙 x) (𝟙 x)
          exact (NatTrans.naturality_apply S (SimplexCategory.δ j).op
            ((ComposableArrows.mk₂ (𝟙 x) (𝟙 x), stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) :
              (nerve C₁ ⊗ Δ[2]) _⦋2⦌)).symm.trans
            (congrArg (S.app (Opposite.op ⦋1⦌))
              (show ((nerve C₁).δ j (ComposableArrows.mk₂ (𝟙 x) (𝟙 x)),
                  (Δ[2]).δ j (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) =
                  (ComposableArrows.mk₁ (𝟙 x),
                    (stdSimplex.map (SimplexCategory.δ j)).app (Opposite.op ⦋1⦌) id1) from
                Prod.ext hcj (stdSimplex.objEquiv.injective
                  ((Category.comp_id (SimplexCategory.δ j)).trans
                    (Category.id_comp (SimplexCategory.δ j)).symm))))
      exact nerve_mk2_tri τ _ _ _ (hδ 2 f.edge hS2).symm (hδ 0 g.edge hS0).symm
        (hδ 1 h.edge hS1).symm _ _ _ _ _ _ _ _ _)

/-- Any Joyal categorical equivalence `nerve C₁ ⟶ nerve C₂` yields an equivalence of ordinary
categories `C₁ ⥤ C₂`! -/
lemma cat_equiv_of_nerve_catEquiv {C₁ C₂ : Type} [SmallCategory C₁] [SmallCategory C₂]
    (f : nerve C₁ ⟶ nerve C₂) (hf : IsCategoricalEquiv f) :
    ∃ F : C₁ ⥤ C₂, F.IsEquivalence := by
  let qObj : ∀ (A B : SSet.{0}), (ssetFun A B) _⦋0⦌ → hoFunctor.obj (ssetFun A B) :=
    fun A B u =>
      (CategoryTheory.Quotient.functor (OneTruncation₂.HoRel₂ ((truncation 2).obj (ssetFun A B)))).obj
        ((Cat.FreeRefl.quotientFunctor _).obj u)
  let zeroOf : ∀ {A B : SSet.{0}}, (A ⟶ B) → (ssetFun A B) _⦋0⦌ :=
    fun {A _} g => ({ app := fun _ => TypeCat.ofHom Prod.fst } : A ⊗ Δ[0] ⟶ A) ≫ g
  have h1 : (hoFunctor.map (ssetPre f (nerve C₁))).toFunctor.IsEquivalence := hf (nerve C₁)
  let F1 := (hoFunctor.map (ssetPre f (nerve C₁))).toFunctor
  let id1 := qObj (nerve C₁) (nerve C₁) (zeroOf (𝟙 (nerve C₁)))
  let g : (ssetFun (nerve C₂) (nerve C₁)) _⦋0⦌ := (F1.objPreimage id1).as.as
  let iso1 : F1.obj (qObj _ _ g) ≅ id1 := F1.objObjPreimageIso id1
  -- Postcomposition `ssetPost f : ssetFun A (nerve C₁) ⟶ ssetFun A (nerve C₂)`!
  let ssetPost : ∀ (A : SSet.{0}), ssetFun A (nerve C₁) ⟶ ssetFun A (nerve C₂) := fun A =>
    { app := fun n => TypeCat.ofHom fun k => k ≫ f
      naturality := fun {_ _} _ => congrArg TypeCat.ofHom (funext fun _ => Category.assoc _ _ _) }
  let P1 := (hoFunctor.map (ssetPost (nerve C₁))).toFunctor
  let F2 := (hoFunctor.map (ssetPre f (nerve C₂))).toFunctor
  have h2 : F2.IsEquivalence := hf (nerve C₂)
  -- `F2 (qObj (g ≫ f)) = P1 (F1 (qObj g)) ≅ P1 (id1) = F2 (qObj (zeroOf (𝟙 (nerve C₂))))`!
  have hL : F2.obj (qObj _ _ (g ≫ f)) = P1.obj (F1.obj (qObj _ _ g)) :=
    congrArg (qObj _ _) (Category.assoc (f ▷ Δ[0]) g f)
  have hR : P1.obj id1 = F2.obj (qObj _ _ (zeroOf (𝟙 (nerve C₂)))) := by
    refine congrArg (qObj _ _) ?_
    apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext cz; rfl
  let iso2f : F2.obj (qObj _ _ (g ≫ f)) ≅ F2.obj (qObj _ _ (zeroOf (𝟙 (nerve C₂)))) :=
    eqToIso hL ≪≫ P1.mapIso iso1 ≪≫ eqToIso hR
  let iso2 : qObj _ _ (g ≫ f) ≅ qObj _ _ (zeroOf (𝟙 (nerve C₂))) :=
    (Functor.FullyFaithful.ofFullyFaithful F2).preimageIso iso2f
  -- Apply `evalHoFun` to get `F : C₁ ⥤ C₂`, `G : C₂ ⥤ C₁` with `F ⋙ G ≅ 𝟭 C₁` and `G ⋙ F ≅ 𝟭 C₂`!
  let F : C₁ ⥤ C₂ := (evalHoFun C₁ C₂).obj (qObj _ _ (zeroOf f))
  let G : C₂ ⥤ C₁ := (evalHoFun C₂ C₁).obj (qObj _ _ g)
  have hev_id : ∀ (C : Type) [SmallCategory C],
      (evalHoFun C C).obj (qObj _ _ (zeroOf (𝟙 (nerve C)))) = 𝟭 C := fun C _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ k => by
      have : ∀ {a b : C} (u : a ⟶ b) (p₁ p₂ : a = a) (q₁ q₂ : b = b),
          eqToHom p₁ ≫ u ≫ eqToHom q₁ = eqToHom p₂ ≫ u ≫ eqToHom q₂ := fun _ _ _ _ _ => rfl
      exact this k _ _ _ _
  have hev_fg : (evalHoFun C₁ C₁).obj (F1.obj (qObj _ _ g)) = F ⋙ G := by
    refine CategoryTheory.Functor.ext
      (fun x => congrArg (fun c => (g.app (Opposite.op ⦋0⦌)
        ((c, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) :
          (nerve C₂ ⊗ Δ[0]) _⦋0⦌)).obj 0) (ComposableArrows.ext₀ rfl))
      fun x y k => ?_
    let ek := f.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ k)
    have h0 : ek.obj 0 = F.obj x :=
      (congrArg (fun c => c.obj 0) (NatTrans.naturality_apply f (SimplexCategory.δ 1).op
        (ComposableArrows.mk₁ k))).symm.trans
        (congrArg (fun c => (f.app (Opposite.op ⦋0⦌) c).obj 0)
          (show (nerve C₁).δ 1 (ComposableArrows.mk₁ k) = ComposableArrows.mk₀ x from
            ComposableArrows.ext₀ rfl))
    have h1 : ek.obj 1 = F.obj y :=
      (congrArg (fun c => c.obj 0) (NatTrans.naturality_apply f (SimplexCategory.δ 0).op
        (ComposableArrows.mk₁ k))).symm.trans
        (congrArg (fun c => (f.app (Opposite.op ⦋0⦌) c).obj 0)
          (show (nerve C₁).δ 0 (ComposableArrows.mk₁ k) = ComposableArrows.mk₀ y from
            ComposableArrows.ext₀ rfl))
    have hfk' : ek = ComposableArrows.mk₁ (F.map k) :=
      ComposableArrows.ext₁ h0 h1 (by
        change ek.hom = eqToHom h0 ≫ (eqToHom h0.symm ≫ ek.hom ≫ eqToHom h1) ≫ eqToHom h1.symm
        simp)
    have hgen : ∀ (e₁ e₂ : (nerve C₁) _⦋1⦌), e₁ = e₂ → ∀ (a₁ b₁ a₂ b₂ : C₁)
        (ha : a₁ = a₂) (hb : b₂ = b₁)
        (p₁ : a₁ = e₁.obj 0) (q₁ : e₁.obj 1 = b₁) (p₂ : a₂ = e₂.obj 0) (q₂ : e₂.obj 1 = b₂),
        eqToHom p₁ ≫ e₁.hom ≫ eqToHom q₁ =
          eqToHom ha ≫ (eqToHom p₂ ≫ e₂.hom ≫ eqToHom q₂) ≫ eqToHom hb := by
      rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; simp
    exact hgen _ _ (congrArg (fun z => g.app (Opposite.op ⦋1⦌)
      ((z, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) :
        (nerve C₂ ⊗ Δ[0]) _⦋1⦌)) hfk') _ _ _ _ _ _ _ _ _ _
  have hev_gf : (evalHoFun C₂ C₂).obj (qObj _ _ (g ≫ f)) = G ⋙ F := by
    refine CategoryTheory.Functor.ext
      (fun x => congrArg (fun c => (f.app (Opposite.op ⦋0⦌) c).obj 0) (ComposableArrows.ext₀ rfl))
      fun x y k => ?_
    let pt1 : (Δ[0]) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    let eg := g.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ k, pt1)
    have heg : eg = ComposableArrows.mk₁ eg.hom :=
      ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    have hmap_eq : ∀ {a₀ b₀ : C₂} {a b a' b' : C₁} (ha : a₀ = F.obj a) (hb : F.obj b = b₀)
        (pa : a = a') (pb : b' = b) (u : a' ⟶ b'),
        eqToHom ha ≫ F.map (eqToHom pa ≫ u ≫ eqToHom pb) ≫ eqToHom hb =
          eqToHom (ha.trans (congrArg F.obj pa)) ≫ F.map u ≫
            eqToHom ((congrArg F.obj pb).trans hb) := by
      rintro _ _ _ _ _ _ rfl rfl rfl rfl u; simp
    refine Eq.trans ?_ (hmap_eq _ _ _ _ eg.hom).symm
    have hgen : ∀ (e₁ e₂ : (nerve C₂) _⦋1⦌), e₁ = e₂ → ∀ (a b : C₂)
        (p₁ : a = e₁.obj 0) (q₁ : e₁.obj 1 = b)
        (a' b' : C₂) (pa : a = a') (pb : b' = b) (p₂ : a' = e₂.obj 0) (q₂ : e₂.obj 1 = b'),
        eqToHom p₁ ≫ e₁.hom ≫ eqToHom q₁ =
          eqToHom pa ≫ (eqToHom p₂ ≫ e₂.hom ≫ eqToHom q₂) ≫ eqToHom pb := by
      rintro _ _ rfl _ _ rfl rfl _ _ rfl rfl _ _; simp
    exact hgen _ _ (congrArg (f.app (Opposite.op ⦋1⦌)) heg) _ _ _ _ _ _ _ _ _ _
  let unitIso : 𝟭 C₁ ≅ F ⋙ G :=
    (eqToIso (hev_id C₁)).symm ≪≫ ((evalHoFun C₁ C₁).mapIso iso1).symm ≪≫ eqToIso hev_fg
  let counitIso : G ⋙ F ≅ 𝟭 C₂ :=
    (eqToIso hev_gf).symm ≪≫ (evalHoFun C₂ C₂).mapIso iso2 ≪≫ eqToIso (hev_id C₂)
  have hfaith_F : F.Faithful := ⟨fun {a b} {u₁ u₂} hu => (cancel_mono (unitIso.hom.app b)).mp
    ((unitIso.hom.naturality u₁).trans
      ((congrArg (unitIso.hom.app a ≫ G.map ·) hu).trans (unitIso.hom.naturality u₂).symm))⟩
  have hfaith_G : G.Faithful := ⟨fun {a b} {u₁ u₂} hu => (cancel_epi (counitIso.hom.app a)).mp
    ((counitIso.hom.naturality u₁).symm.trans
      ((congrArg (F.map · ≫ counitIso.hom.app b) hu).trans (counitIso.hom.naturality u₂)))⟩
  have hfull_F : F.Full := ⟨fun {a b} w =>
    ⟨unitIso.hom.app a ≫ G.map w ≫ unitIso.inv.app b, hfaith_G.map_injective
      ((cancel_epi (unitIso.hom.app a)).mp (by
        have hn := unitIso.hom.naturality (unitIso.hom.app a ≫ G.map w ≫ unitIso.inv.app b)
        dsimp at hn
        rw [← hn, Category.assoc, Category.assoc, unitIso.inv_hom_id_app]
        exact congrArg (unitIso.hom.app a ≫ ·) (Category.comp_id (G.map w))))⟩⟩
  exact ⟨F, { faithful := hfaith_F, full := hfull_F,
              essSurj := ⟨fun b => ⟨G.obj b, ⟨counitIso.app b⟩⟩⟩ }⟩

lemma not_quasicategoryEquiv_D2
    (hnot : ∀ F : D2 ⥤ (D2 ⥤ D2), ¬ F.IsEquivalence) :
    ¬ QuasicategoryEquiv (nerve D2) (ssetFun (nerve D2) (nerve D2)) := by
  rintro ⟨f, hf⟩
  have hiso_ce : IsCategoricalEquiv isoFunD2.hom :=
    isCategoricalEquiv_of_inv isoFunD2.hom isoFunD2.inv isoFunD2.hom_inv_id isoFunD2.inv_hom_id
  obtain ⟨F, hF⟩ := cat_equiv_of_nerve_catEquiv (f ≫ isoFunD2.hom) (isCategoricalEquiv_comp hf hiso_ce)
  exact hnot F hF

end M4B2

section FinalAssembly
open M5 M12 M1B M3 M3B M4A M4B1 M4B2

lemma W2_twoOutOfSix : HasTwoOutOfSix W2 :=
  fun _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial, trivial, trivial⟩

lemma W2_threeArrow : HasThreeArrowCalculus W2 :=
  ⟨U2, V2, U2_isMultiplicative, V2_isMultiplicative,
   fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
   ⟨{ mid := fun ⦃_ Y⦄ _ _ => Y
      leftMap := fun ⦃_ _⦄ w _ => w
      rightMap := fun ⦃_ Y⦄ _ _ => 𝟙 Y
      left_mem := fun ⦃_ _⦄ _ _ => trivial
      right_mem := fun ⦃_ _⦄ _ _ => ⟨rfl, rfl⟩
      fac := fun ⦃_ _⦄ w _ => Category.comp_id w
      midMap := fun ⦃_ _ _ _⦄ {_ _} _ _ _ β _ => β
      midMap_left := fun ⦃_ _ _ _⦄ {_ _} _ _ _ _ hsq => hsq
      midMap_right := fun ⦃_ _ _ _⦄ {_ _} _ _ _ β _ =>
        (Category.comp_id β).trans (Category.id_comp β).symm
      midMap_id := fun ⦃_ _⦄ {_} _ _ => rfl
      midMap_comp := fun ⦃_ _ _ _ _ _⦄ {_ _ _} _ _ _ _ _ _ _ _ _ _ => rfl }⟩,
   ⟨{ apex := fun ⦃X Y X'⦄ _ _ _ => X + Y + X' + 1
      inl := fun ⦃X Y X'⦄ _ _ f =>
        ⟨f.bit, Or.inl (Nat.lt_succ_of_le (le_trans (Nat.le_add_left Y X) (Nat.le_add_right _ X')))⟩
      inr := fun ⦃X Y X'⦄ u _ _ =>
        ⟨u.bit, Or.inl (Nat.lt_succ_of_le (Nat.le_add_left X' (X + Y)))⟩
      inr_mem := fun ⦃_ _ _⦄ _ _ _ => trivial
      comm := fun ⦃_ _ _⦄ u _ f => c2_leftOre_comm u f
      apexMap := fun ⦃_ _ _ _ _ _⦄ {_ _} _ _ _ _ αX αY αX' _ _ =>
        c2_leftOre_map αX αY αX'
      apexMap_inl := fun ⦃_ _ _ _ _ _⦄ {_ _} _ _ f₀ f₁ αX αY αX' _ hf =>
        c2_leftOre_inl f₀ f₁ αX αY αX' hf
      apexMap_inr := fun ⦃_ _ _ _ _ _⦄ {u₀ u₁} _ _ _ _ αX αY αX' hu _ =>
        c2_leftOre_inr u₀ u₁ αX αY αX' hu
      apexMap_id := fun ⦃_ _ _⦄ {_} _ _ _ _ => c2Hom_ext rfl
      apexMap_comp := fun ⦃_ _ _ _ _ _ _ _ _⦄ {_ _ _} _ _ _ _ _ _
          αX αY αX' βX βY βX' _ _ _ _ _ _ =>
        c2_leftOre_comp αX αY αX' βX βY βX' }⟩,
   ⟨{ apex := fun ⦃_ _ X'⦄ _ _ _ => X'
      fst := fun ⦃_ _ X'⦄ _ _ _ => 𝟙 X'
      snd := fun ⦃_ _ _⦄ f _ hv => f ≫ eqToHom hv.choose.symm
      fst_mem := fun ⦃_ _ _⦄ _ _ _ => ⟨rfl, rfl⟩
      comm := fun ⦃X Y _⦄ f v hv => by
        have hgen : ∀ (e : X = Y), v = eqToHom e → 𝟙 _ ≫ f = (f ≫ eqToHom e.symm) ≫ v := by
          rintro rfl rfl; simp
        exact hgen hv.choose hv.choose_spec
      apexMap := fun ⦃_ _ _ _ _ _⦄ _ _ {_ _} _ _ αX' _ _ _ _ => αX'
      apexMap_fst := fun ⦃_ _ _ _ _ _⦄ _ _ {_ _} _ _ αX' _ _ _ _ =>
        (Category.comp_id αX').trans (Category.id_comp αX').symm
      apexMap_snd := fun ⦃X₀ Y₀ _ X₁ Y₁ _⦄ f₀ f₁ {v₀ v₁} hv₀ hv₁ αX' _ αX hf hv => by
        have hgen : ∀ (e₀ : X₀ = Y₀) (e₁ : X₁ = Y₁),
            v₀ = eqToHom e₀ → v₁ = eqToHom e₁ →
            αX' ≫ f₁ ≫ eqToHom e₁.symm = (f₀ ≫ eqToHom e₀.symm) ≫ αX := by
          rintro rfl rfl rfl rfl
          simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hv ⊢
          rw [← hv]; exact hf.symm
        exact hgen hv₀.choose hv₁.choose hv₀.choose_spec hv₁.choose_spec
      apexMap_id := fun ⦃_ _ _⦄ _ {_} _ _ _ => rfl
      apexMap_comp := fun ⦃_ _ _ _ _ _ _ _ _⦄ _ _ _ {_ _ _} _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ => rfl }⟩⟩

lemma hornKit_inst : HornKit where
  inner k hk0 hkl F hcompat := horn_fill_faces k hk0 hkl F hcompat
  left m F hcompat hiso := special_left_horn_faces m F hcompat hiso
  attach := fun {_ _} A {_} k τ hτ hσ hnot hfaces f₀ w hw =>
    let r := subcomplex_horn_attach A k τ hτ hσ hnot hfaces f₀ w hw
    ⟨r.1, r.2.1, r.2.2⟩
  strictMono := fun {_ _ _} h {_} β z hz => isNonDeg_strictMono h β z hz
  fin_le := fun {_ _ _} h => strictMono_fin_le h
  fin_id := fun {_ _} h t => strictMono_fin_self_id h t
  mem_ofSimplex := fun {_ _} τ {_} x => mem_ofSimplex_iff τ x

lemma classify_horn_inst {m : ℕ} (k : Fin (m + 2)) {n : SimplexCategory} (α : n ⟶ ⦋m + 1⦌) :
    (∃ (j : Fin (m + 2)) (α' : n ⟶ ⦋m⦌), j ≠ k ∧ α' ≫ SimplexCategory.δ j = α) ∨
    Function.Surjective α.toOrderHom ∨
    (∃ α₀ : n ⟶ ⦋m⦌, Function.Surjective α₀.toOrderHom ∧ α = α₀ ≫ SimplexCategory.δ k) := by
  by_cases h1 : ∃ j : Fin (m + 2), j ≠ k ∧ ∀ t, α.toOrderHom t ≠ j
  · obtain ⟨j, hjk, hj⟩ := h1
    exact Or.inl ⟨j, factorThroughδ α j hj, hjk, factorThroughδ_comp α j hj⟩
  · push Not at h1
    by_cases hk : ∃ t, α.toOrderHom t = k
    · refine Or.inr (Or.inl fun j => ?_)
      by_cases hjk : j = k
      · exact hjk ▸ hk
      · exact h1 j hjk
    · have hk' : ∀ t, α.toOrderHom t ≠ k := fun t e => hk ⟨t, e⟩
      refine Or.inr (Or.inr ⟨factorThroughδ α k hk', fun i => ?_,
        (factorThroughδ_comp α k hk').symm⟩)
      obtain ⟨t, ht⟩ := h1 (k.succAbove i) (Fin.succAbove_ne k i)
      refine ⟨t, ?_⟩
      apply Fin.succAbove_right_injective (p := k)
      exact (congrArg (fun f : n ⟶ ⦋m + 1⦌ => f.toOrderHom t)
        (factorThroughδ_comp α k hk')).trans ht

lemma boxKit_inst : BoxKit where
  prism q d p hp hqd _ f₀ hsp :=
    prism_horn_extend hornKit_inst q d p hp hqd f₀ (fun hp0 => by
      subst hp0; exact hsp rfl)
  prism01_mem := prismEdge01_mem
  classify_horn := classify_horn_inst
  surj_sec := fun {_ _} α h => let ⟨ι, hι, _⟩ := surj_section_through α h 0; ⟨ι, hι⟩
  ez_dim := ez_unique_dim
  ez_map := fun {_ _ _ _} h1 {_ _ _} h2 h3 => (ez_unique_map h1 h2 h3).1
  mem_bdry := mem_boundary_iff_not_surj

lemma innerFills_of_qc (Q : SSet.{0}) [Quasicategory Q] : InnerFills Q where
  f21 f0 f2 h02 := by
    let F : Fin 3 → Q _⦋1⦌ := ![f0, f0, f2]
    obtain ⟨w, hw⟩ := horn_fill_faces (X := Q) (n := 0) 1 (by simp) (by simp)
      (fun j _ => F j)
      (fun i j hij hi hj => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hj
        · exact h02
        · exact absurd rfl hi
        · exact absurd rfl hi)
    exact ⟨w, hw 0 (by simp), hw 2 (by simp)⟩
  f31 f0 f2 f3 h02 h03 h23 := by
    let F : Fin 4 → Q _⦋2⦌ := ![f0, f0, f2, f3]
    obtain ⟨w, hw⟩ := horn_fill_faces (X := Q) (n := 1) 1 (by simp) (by simp)
      (fun j _ => F j)
      (fun i j hij hi hj => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hj
        · exact h02
        · exact h03
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd hij (by simp)
        · exact absurd hij (by simp)
        · exact h23)
    exact ⟨w, hw 0 (by simp), hw 2 (by simp), hw 3 (by simp)⟩
  f32 f0 f1 f3 h01 h03 h13 := by
    let F : Fin 4 → Q _⦋2⦌ := ![f0, f1, f0, f3]
    obtain ⟨w, hw⟩ := horn_fill_faces (X := Q) (n := 1) 2 (by simp) (by simp)
      (fun j _ => F j)
      (fun i j hij hi hj => by
        fin_cases i <;> fin_cases j
        · exact h01
        · exact absurd rfl hj
        · exact h03
        · exact absurd hij (by simp)
        · exact absurd rfl hj
        · exact h13
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd rfl hi)
    exact ⟨w, hw 0 (by simp), hw 1 (by simp), hw 3 (by simp)⟩

lemma m2Kit_inst : M2Kit where
  box_attach := box_horn_attach boxKit_inst
  horn_attach := fun {_ _} A {_} p τ hτ hσ hnot hfaces f₀ w hw =>
    let r := subcomplex_horn_attach A p τ hτ hσ hnot hfaces f₀ w hw
    ⟨r.1, r.2.1, r.2.2⟩
  sm_eq_δ := fun {_} _ hsm =>
    let ⟨j, hj⟩ := strictMono_eq_δ hsm
    ⟨j, by apply SimplexCategory.Hom.ext; apply OrderHom.ext; exact funext hj⟩
  nd_sm := fun {_ _ _ _ _ _} hnd heq => isNonDeg_strictMono hnd _ _ heq
  mem_bdry := fun {_ _} α => mem_boundary_iff_not_surj α
  qiso_id := fun {_} x => isQuasiIso_id x
  qiso_2of3 := fun {_} [_] σ => isQuasiIso_two_of_three (innerFills_of_qc _) σ
  nerve_inv_iff := fun {_} [_] {_} [_] φ {_ _} w =>
    isIso_nerve_inverts_iff (innerFills_of_qc _) φ w

lemma sliceAt_eq_sliceAt0 (A : SSet.{0}) (b : WalkingIso) :
    sliceAt A b = sliceAt0 A b := by
  apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext a
  refine Prod.ext rfl ?_
  induction n using Opposite.rec with | op m =>
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => PUnit.ext _ _)
  have h1 := NatTrans.naturality_apply (walkingIsoPt b)
    (SimplexCategory.const m ⦋0⦌ 0).op (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))
  have htop : (walkingIsoPt b).app (Opposite.op ⦋0⦌) (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌)) =
      ComposableArrows.mk₀ b :=
    Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve WalkingIso) (n := ⦋0⦌))
      (ComposableArrows.mk₀ b)
  have harg : (walkingIsoPt b).app (Opposite.op m)
      ((stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{0})).app (Opposite.op m)
        (((ρ_ A).inv.app (Opposite.op m) a).2)) =
      (walkingIsoPt b).app (Opposite.op m)
        ((Δ[0]).map (SimplexCategory.const m ⦋0⦌ 0).op (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))) :=
    congrArg ((walkingIsoPt b).app (Opposite.op m)) (hom_to_d0_eq _ _)
  exact congrArg (fun c : (nerve WalkingIso) _⦋m.len⦌ => c.obj i)
    (harg.trans (h1.trans (congrArg ((nerve WalkingIso).map _) htop)))

lemma pi2_isInftyLocalization :
    IsInftyLocalization W2 (nerve D2) (nerveFunctor.map pi2.toCatHom) := by
  have hpi : InvertsMorphisms W2 (nerve D2) (nerveFunctor.map pi2.toCatHom) :=
    inverts_of_isIso_target W2 pi2 d2_all_isIso
  have hretr : InvertsMorphisms WM2 (nerve D2) (nerveFunctor.map retrM2.toCatHom) :=
    inverts_of_isIso_target WM2 retrM2 d2_all_isIso
  refine ⟨hpi, fun E _ => ?_⟩
  have hfac : localizationPrecomp (nerveFunctor.map pi2.toCatHom) hpi E =
      localizationPrecomp (nerveFunctor.map retrM2.toCatHom) hretr E ≫ inclC2Pre E := by
    apply NatTrans.ext; funext n; apply congrArg TypeCat.ofHom; funext g
    apply Subtype.ext; apply NatTrans.ext; funext m; apply congrArg TypeCat.ofHom; funext cz
    rfl
  have h1 : IsCategoricalEquiv
      (localizationPrecomp (nerveFunctor.map retrM2.toCatHom) hretr E) :=
    retrM2_isCategoricalEquiv (walkingIso_prod_extend boxKit_inst)
      (fun {_} [_] {_} [_] φ {_ _} w => isIso_nerve_inverts_iff (innerFills_of_qc _) φ w)
      (fun φ ψ hret H h0 h1 Q => ssetPre_homotopy_isEquivalence φ ψ hret H
        ((congrArg (· ≫ H) (sliceAt_eq_sliceAt0 _ false)).trans h0)
        ((congrArg (· ≫ H) (sliceAt_eq_sliceAt0 _ true)).trans h1) Q)
      E hretr
  have h2 : IsCategoricalEquiv (inclC2Pre E) :=
    fun Q _ => trivialFib_isCategoricalEquiv (inclC2Pre_isTrivialFib m2Kit_inst E) Q
  exact Eq.mp (congrArg IsCategoricalEquiv hfac.symm) (isCategoricalEquiv_comp h1 h2)

lemma cd_isInftyLocalization :
    IsInftyLocalization (objectwise W2 D2) (nerve D2)
      (nerveFunctor.map evD2.toCatHom ≫ nerveFunctor.map pi2.toCatHom) :=
  isInftyLocalization_of_strictIso evD2 constD2 evD2_comp_constD2 constD2_comp_evD2
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) pi2_isInftyLocalization

end FinalAssembly
end OMA.P_mo_173540

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173540.main) := fun h =>
  OMA.P_mo_173540.M4B2.not_quasicategoryEquiv_D2
    OMA.P_mo_173540.M5.not_equiv_D2_endD2
    (h OMA.P_mo_173540.M5.C2 OMA.P_mo_173540.M5.W2
      OMA.P_mo_173540.M5.W2_isMultiplicative
      OMA.P_mo_173540.W2_twoOutOfSix
      OMA.P_mo_173540.W2_threeArrow
      OMA.P_mo_173540.M5.D2
      (nerve OMA.P_mo_173540.M5.D2)
      (nerveFunctor.map OMA.P_mo_173540.M5.pi2.toCatHom)
      OMA.P_mo_173540.pi2_isInftyLocalization
      (nerve OMA.P_mo_173540.M5.D2)
      (nerveFunctor.map OMA.P_mo_173540.M5.evD2.toCatHom ≫
        nerveFunctor.map OMA.P_mo_173540.M5.pi2.toCatHom)
      OMA.P_mo_173540.cd_isInftyLocalization)
