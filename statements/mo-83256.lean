import Mathlib

/-!
# Equivalence of Groupoid Functors and Principal Bibundles (Right-`H`-Torsors)

Source: https://mathoverflow.net/questions/83256

MathOverflow question 83256 compares two descriptions of morphisms between
groupoids `G` and `H`: internal anafunctors (using pullbacks/limits) and
principal bibundles / right-`H`-torsors (using quotients/coends/colimits).

For ordinary (discrete) groupoids `G` and `H` (with `G₀, G₁` and `H₀, H₁`),
this statement formalizes:
1. A **right-principal `(G, H)`-bibundle** is a span `G₀ ←[a_L] P →[a_R] H₀`
   with commuting left `G`-action and right `H`-action such that `a_L` is
   surjective and the right `H`-action is free and transitive on every fiber of
   `a_L` (i.e., `P → G₀` is a right `H`-torsor).
2. **Bundlization:** every functor `F : G ⥤ H` induces a canonical right-principal
   `(G, H)`-bibundle `bun F` with total space `Σ x : G₀, Σ y : H₀, F x ⟶ y`.
3. **Composition of bibundles:** given right-principal bibundles `P : G → H` and
   `Q : H → K`, the balanced quotient `P ⊗_H Q := (P ×_{H₀} Q) / H` is a
   right-principal `(G, K)`-bibundle.
4. **Equivalence (bijection) of isomorphism classes:** `bun F₁ ≅ bun F₂` (as
   equivariant bibundles over `G₀ × H₀`) holds iff `F₁ ≅ F₂` naturally, and
   every right-principal `(G, H)`-bibundle is isomorphic to `bun F` for some
   functor `F : G ⥤ H` (using choice of a section of `a_L : P → G₀`).
5. **Compatibility with composition:** `bun (F ⋙ E) ≅ bun F ⊗_H bun E`.

What is not stated: the smooth/topological Lie groupoid setting requiring local
sections of surjective submersions.

Credit: @yhay81
-/

namespace OMA.S_mo_83256

open CategoryTheory

universe u v

/-- A right-principal `(G, H)`-bibundle between groupoids `G` and `H`. -/
structure PrinBibundle (G H : Type u) [Groupoid.{v} G] [Groupoid.{v} H] where
  P : Type (max u v)
  aL : P → G
  aR : P → H
  actL : ∀ {x y : G} (g : x ⟶ y) (p : P), aL p = x → P
  actR : ∀ {w z : H} (p : P) (h : w ⟶ z), aR p = w → P
  aL_actL : ∀ {x y : G} (g : x ⟶ y) (p : P) (hp : aL p = x), aL (actL g p hp) = y
  aR_actL : ∀ {x y : G} (g : x ⟶ y) (p : P) (hp : aL p = x), aR (actL g p hp) = aR p
  aL_actR : ∀ {w z : H} (p : P) (h : w ⟶ z) (hp : aR p = w), aL (actR p h hp) = aL p
  aR_actR : ∀ {w z : H} (p : P) (h : w ⟶ z) (hp : aR p = w), aR (actR p h hp) = z
  actL_id : ∀ (p : P), actL (𝟙 (aL p)) p rfl = p
  actR_id : ∀ (p : P), actR p (𝟙 (aR p)) rfl = p
  actL_comp : ∀ {x y z : G} (g₁ : x ⟶ y) (g₂ : y ⟶ z) (p : P) (hp : aL p = x),
    actL g₂ (actL g₁ p hp) (aL_actL g₁ p hp) = actL (g₁ ≫ g₂) p hp
  actR_comp : ∀ {w y z : H} (p : P) (h₁ : w ⟶ y) (h₂ : y ⟶ z) (hp : aR p = w),
    actR (actR p h₁ hp) h₂ (aR_actR p h₁ hp) = actR p (h₁ ≫ h₂) hp
  comm : ∀ {x y : G} {w z : H} (g : x ⟶ y) (p : P) (h : w ⟶ z) (hL : aL p = x) (hR : aR p = w),
    actR (actL g p hL) h ((aR_actL g p hL).trans hR) =
      actL g (actR p h hR) ((aL_actR p h hR).trans hL)
  surjL : Function.Surjective aL
  transR : ∀ (p q : P), aL p = aL q → ∃! h : aR p ⟶ aR q, actR p h rfl = q

/-- Helper: right action by `eqToHom` is the identity. -/
def actR_eqToHom {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H] (B : PrinBibundle G H)
    {w z : H} (p : B.P) (hw : B.aR p = w) (he : w = z) :
    B.actR p (eqToHom he) hw = p := by
  subst he; subst hw; exact B.actR_id p

/-- Helper: left action by `eqToHom` is the identity. -/
def actL_eqToHom {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H] (B : PrinBibundle G H)
    {x y : G} (p : B.P) (hx : B.aL p = x) (he : x = y) :
    B.actL (eqToHom he) p hx = p := by
  subst he; subst hx; exact B.actL_id p

/-- Isomorphism of right-principal `(G, H)`-bibundles. -/
def BibundleIso {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H]
    (B₁ B₂ : PrinBibundle G H) : Prop :=
  ∃ (e : B₁.P ≃ B₂.P) (hL : ∀ p, B₂.aL (e p) = B₁.aL p) (hR : ∀ p, B₂.aR (e p) = B₁.aR p),
    (∀ {x y : G} (g : x ⟶ y) (p : B₁.P) (hp : B₁.aL p = x),
      e (B₁.actL g p hp) = B₂.actL g (e p) ((hL p).trans hp)) ∧
    (∀ {w z : H} (p : B₁.P) (h : w ⟶ z) (hp : B₁.aR p = w),
      e (B₁.actR p h hp) = B₂.actR (e p) h ((hR p).trans hp))

/-- Bundlization of a functor `F : G ⥤ H`: `P = Σ x : G, Σ y : H, F x ⟶ y`. -/
def bun {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H] (F : G ⥤ H) : PrinBibundle G H where
  P := Σ (x : G) (y : H), F.obj x ⟶ y
  aL p := p.1
  aR p := p.2.1
  actL {x y} g p hp := by
    rcases p with ⟨x', w, u⟩
    dsimp only at hp
    subst hp
    exact ⟨y, w, F.map (Groupoid.inv g) ≫ u⟩
  actR {w z} p h hp := by
    rcases p with ⟨x, w', u⟩
    dsimp only at hp
    subst hp
    exact ⟨x, z, u ≫ h⟩
  aL_actL {x y} g p hp := by rcases p with ⟨x', w, u⟩; dsimp only at hp; subst hp; rfl
  aR_actL {x y} g p hp := by rcases p with ⟨x', w, u⟩; dsimp only at hp; subst hp; rfl
  aL_actR {w z} p h hp := by rcases p with ⟨x, w', u⟩; dsimp only at hp; subst hp; rfl
  aR_actR {w z} p h hp := by rcases p with ⟨x, w', u⟩; dsimp only at hp; subst hp; rfl
  actL_id := by
    rintro ⟨x, w, u⟩
    dsimp only; congr 1; congr 1
    simp
  actR_id := by
    rintro ⟨x, w, u⟩
    dsimp only; congr 1; congr 1
    exact Category.comp_id u
  actL_comp := by
    rintro x y z g₁ g₂ ⟨x', w, u⟩ hp
    dsimp only at hp; subst hp
    dsimp only; congr 1; congr 1
    simp [Category.assoc]
  actR_comp := by
    rintro w y z ⟨x, w', u⟩ h₁ h₂ hp
    dsimp only at hp; subst hp
    dsimp only; congr 1; congr 1
    exact Category.assoc u h₁ h₂
  comm := by
    rintro x y w z g ⟨x', w', u⟩ h hL hR
    dsimp only at hL hR; subst hL; subst hR
    dsimp only; congr 1; congr 1
    exact Category.assoc _ u h
  surjL x := ⟨⟨x, F.obj x, 𝟙 (F.obj x)⟩, rfl⟩
  transR := by
    rintro ⟨x₁, w₁, u₁⟩ ⟨x₂, w₂, u₂⟩ hx
    dsimp only at hx; subst hx
    refine ⟨Groupoid.inv u₁ ≫ u₂, ?_, ?_⟩
    · dsimp only; congr 1; congr 1; simp
    · intro h hh
      have hh' : u₁ ≫ h = u₂ := by
        simpa [Sigma.mk.inj_iff] using hh
      calc h = (Groupoid.inv u₁ ≫ u₁) ≫ h := by simp
        _ = Groupoid.inv u₁ ≫ (u₁ ≫ h) := Category.assoc _ _ _
        _ = Groupoid.inv u₁ ≫ u₂ := by rw [hh']

/-- Fiber-product relation defining the balanced tensor product `B₁ ⊗_H B₂`. -/
def compSetoid {G H K : Type u} [Groupoid.{v} G] [Groupoid.{v} H] [Groupoid.{v} K]
    (B₁ : PrinBibundle G H) (B₂ : PrinBibundle H K) :
    Setoid { pq : B₁.P × B₂.P // B₁.aR pq.1 = B₂.aL pq.2 } where
  r a b := ∃ h : B₁.aR a.1.1 ⟶ B₁.aR b.1.1,
    B₁.actR a.1.1 h rfl = b.1.1 ∧
    B₂.actL h a.1.2 a.2.symm = b.1.2
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨p, q⟩, hpq⟩
      refine ⟨𝟙 (B₁.aR p), B₁.actR_id p, ?_⟩
      dsimp only at hpq ⊢
      have hgen : ∀ (x : H) (hx : B₂.aL q = x), B₂.actL (𝟙 x) q hx = q := by
        intro x hx; subst hx; exact B₂.actL_id q
      exact hgen (B₁.aR p) hpq.symm
    · rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ ⟨h, hp, hq⟩
      dsimp only at h1 h2 hp hq ⊢
      refine ⟨Groupoid.inv h, ?_, ?_⟩
      · calc B₁.actR p₂ (Groupoid.inv h) rfl
            = B₁.actR (B₁.actR p₁ h rfl) (Groupoid.inv h) (B₁.aR_actR p₁ h rfl) := by
              have haux : ∀ (p' : B₁.P), p' = p₂ → ∀ (heR : B₁.aR p' = B₁.aR p₂),
                  B₁.actR p₂ (Groupoid.inv h) rfl = B₁.actR p' (Groupoid.inv h) heR := by
                rintro p' rfl heR; rfl
              exact haux _ hp _
          _ = B₁.actR p₁ (h ≫ Groupoid.inv h) rfl := B₁.actR_comp p₁ h (Groupoid.inv h) rfl
          _ = B₁.actR p₁ (𝟙 (B₁.aR p₁)) rfl := by simp
          _ = p₁ := B₁.actR_id p₁
      · calc B₂.actL (Groupoid.inv h) q₂ h2.symm
            = B₂.actL (Groupoid.inv h) (B₂.actL h q₁ h1.symm) (B₂.aL_actL h q₁ h1.symm) := by
              have haux : ∀ (q' : B₂.P), q' = q₂ → ∀ (heL : B₂.aL q' = B₁.aR p₂),
                  B₂.actL (Groupoid.inv h) q₂ h2.symm = B₂.actL (Groupoid.inv h) q' heL := by
                rintro q' rfl heL; rfl
              exact haux _ hq _
          _ = B₂.actL (h ≫ Groupoid.inv h) q₁ h1.symm := B₂.actL_comp h (Groupoid.inv h) q₁ h1.symm
          _ = q₁ := by
              have hgen : ∀ (x : H) (hx : B₂.aL q₁ = x), B₂.actL (𝟙 x) q₁ hx = q₁ := by
                intro x hx; subst hx; exact B₂.actL_id q₁
              simpa using hgen (B₁.aR p₁) h1.symm
    · rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ ⟨⟨p₃, q₃⟩, h3⟩ ⟨h₁₂, hp1, hq1⟩ ⟨h₂₃, hp2, hq2⟩
      dsimp only at h1 h2 h3 hp1 hq1 hp2 hq2 ⊢
      refine ⟨h₁₂ ≫ h₂₃, ?_, ?_⟩
      · calc B₁.actR p₁ (h₁₂ ≫ h₂₃) rfl
            = B₁.actR (B₁.actR p₁ h₁₂ rfl) h₂₃ (B₁.aR_actR p₁ h₁₂ rfl) :=
              (B₁.actR_comp p₁ h₁₂ h₂₃ rfl).symm
          _ = B₁.actR p₂ h₂₃ rfl := by
              have haux : ∀ (p' : B₁.P), p' = p₂ → ∀ (heR : B₁.aR p' = B₁.aR p₂),
                  B₁.actR p' h₂₃ heR = B₁.actR p₂ h₂₃ rfl := by
                rintro p' rfl heR; rfl
              exact haux _ hp1 _
          _ = p₃ := hp2
      · calc B₂.actL (h₁₂ ≫ h₂₃) q₁ h1.symm
            = B₂.actL h₂₃ (B₂.actL h₁₂ q₁ h1.symm) (B₂.aL_actL h₁₂ q₁ h1.symm) :=
              (B₂.actL_comp h₁₂ h₂₃ q₁ h1.symm).symm
          _ = B₂.actL h₂₃ q₂ h2.symm := by
              have haux : ∀ (q' : B₂.P), q' = q₂ → ∀ (heL : B₂.aL q' = B₁.aR p₂),
                  B₂.actL h₂₃ q' heL = B₂.actL h₂₃ q₂ h2.symm := by
                rintro q' rfl heL; rfl
              exact haux _ hq1 _
          _ = q₃ := hq2

/-- Balanced composition `B₁ ⊗_H B₂` of right-principal bibundles. -/
noncomputable def compBibundle {G H K : Type u} [Groupoid.{v} G] [Groupoid.{v} H] [Groupoid.{v} K]
    (B₁ : PrinBibundle G H) (B₂ : PrinBibundle H K) : PrinBibundle G K := by
  classical
  let mkQ (a : { pq : B₁.P × B₂.P // B₁.aR pq.1 = B₂.aL pq.2 }) : Quotient (compSetoid B₁ B₂) :=
    Quotient.mk (compSetoid B₁ B₂) a
  let aL_fn : Quotient (compSetoid B₁ B₂) → G := Quotient.lift (fun a => B₁.aL a.1.1) (by
    rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ ⟨h, hp, _⟩
    dsimp only at hp ⊢; rw [← hp, B₁.aL_actR])
  let aR_fn : Quotient (compSetoid B₁ B₂) → K := Quotient.lift (fun a => B₂.aR a.1.2) (by
    rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ ⟨h, _, hq⟩
    dsimp only at hq ⊢; rw [← hq, B₂.aR_actL])
  let actL_fn : ∀ {x y : G} (g : x ⟶ y) (p : Quotient (compSetoid B₁ B₂)),
      Quotient (compSetoid B₁ B₂) := fun {x y} g =>
    Quotient.lift (fun a =>
      if h : B₁.aL a.1.1 = x then
        mkQ ⟨(B₁.actL g a.1.1 h, a.1.2), (B₁.aR_actL g a.1.1 h).trans a.2⟩
      else mkQ a) (by
      rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ ⟨h, hp, hq⟩
      dsimp only at h1 h2 hp hq ⊢
      have hL_eq : B₁.aL p₁ = B₁.aL p₂ := by rw [← hp, B₁.aL_actR]
      by_cases hx : B₁.aL p₁ = x
      · have hx2 : B₁.aL p₂ = x := hL_eq.symm.trans hx
        rw [dif_pos hx, dif_pos hx2]
        apply Quotient.sound
        let e₁ : B₁.aR (B₁.actL g p₁ hx) = B₁.aR p₁ := B₁.aR_actL g p₁ hx
        let e₂ : B₁.aR (B₁.actL g p₂ hx2) = B₁.aR p₂ := B₁.aR_actL g p₂ hx2
        refine ⟨eqToHom e₁ ≫ h ≫ eqToHom e₂.symm, ?_, ?_⟩
        · dsimp only
          rw [← B₁.actR_comp, ← B₁.actR_comp]
          have s1 : B₁.actR (B₁.actL g p₁ hx) (eqToHom e₁) rfl = B₁.actL g p₁ hx :=
            actR_eqToHom B₁ _ rfl e₁
          have s2 : B₁.actR (B₁.actR (B₁.actL g p₁ hx) (eqToHom e₁) rfl) h
              (B₁.aR_actR _ _ _) = B₁.actR (B₁.actL g p₁ hx) h e₁ := by
            have ha : ∀ (u : B₁.P), u = B₁.actL g p₁ hx → ∀ (hr : B₁.aR u = B₁.aR p₁),
                B₁.actR u h hr = B₁.actR (B₁.actL g p₁ hx) h e₁ := by rintro u rfl hr; rfl
            exact ha _ s1 _
          have s3 : B₁.actR (B₁.actL g p₁ hx) h e₁ =
              B₁.actL g (B₁.actR p₁ h rfl) ((B₁.aL_actR p₁ h rfl).trans hx) :=
            B₁.comm g p₁ h hx rfl
          have s4 : B₁.actL g (B₁.actR p₁ h rfl) ((B₁.aL_actR p₁ h rfl).trans hx) =
              B₁.actL g p₂ hx2 := by
            have ha : ∀ (u : B₁.P), u = p₂ → ∀ (hl : B₁.aL u = x),
                B₁.actL g u hl = B₁.actL g p₂ hx2 := by rintro u rfl hl; rfl
            exact ha _ hp _
          have s5 : ∀ (u : B₁.P), u = B₁.actL g p₂ hx2 → ∀ (hr : B₁.aR u = B₁.aR p₂),
              B₁.actR u (eqToHom e₂.symm) hr = B₁.actL g p₂ hx2 := by
            rintro u rfl hr; exact actR_eqToHom B₁ _ hr e₂.symm
          exact s5 _ (s2.trans (s3.trans s4)) _
        · dsimp only
          rw [← B₂.actL_comp, ← B₂.actL_comp]
          have s1 : B₂.actL (eqToHom e₁) q₁ (e₁.trans h1).symm = q₁ :=
            actL_eqToHom B₂ q₁ _ e₁
          have s2 : B₂.actL h (B₂.actL (eqToHom e₁) q₁ (e₁.trans h1).symm) (B₂.aL_actL _ _ _) =
              B₂.actL h q₁ h1.symm := by
            have ha : ∀ (u : B₂.P), u = q₁ → ∀ (hl : B₂.aL u = B₁.aR p₁),
                B₂.actL h u hl = B₂.actL h q₁ h1.symm := by rintro u rfl hl; rfl
            exact ha _ s1 _
          have s3 : ∀ (u : B₂.P), u = q₂ → ∀ (hl : B₂.aL u = B₁.aR p₂),
              B₂.actL (eqToHom e₂.symm) u hl = q₂ := by
            rintro u rfl hl; exact actL_eqToHom B₂ u hl e₂.symm
          exact s3 _ (s2.trans hq) _
      · have hx2 : ¬ (B₁.aL p₂ = x) := fun hh => hx (hL_eq.trans hh)
        rw [dif_neg hx, dif_neg hx2]
        exact Quotient.sound ⟨h, hp, hq⟩)
  let actR_fn : ∀ {w z : K} (p : Quotient (compSetoid B₁ B₂)) (k : w ⟶ z),
      Quotient (compSetoid B₁ B₂) := fun {w z} p k =>
    Quotient.lift (fun a =>
      if h : B₂.aR a.1.2 = w then
        mkQ ⟨(a.1.1, B₂.actR a.1.2 k h), a.2.trans (B₂.aL_actR a.1.2 k h).symm⟩
      else mkQ a) (by
      rintro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ ⟨h, hp, hq⟩
      dsimp only at h1 h2 hp hq ⊢
      have hR_eq : B₂.aR q₁ = B₂.aR q₂ := by rw [← hq, B₂.aR_actL]
      by_cases hw : B₂.aR q₁ = w
      · have hw2 : B₂.aR q₂ = w := hR_eq.symm.trans hw
        rw [dif_pos hw, dif_pos hw2]
        apply Quotient.sound
        refine ⟨h, hp, ?_⟩
        dsimp only
        rw [← B₂.comm h q₁ k h1.symm hw]
        have ha : ∀ (u : B₂.P), u = q₂ → ∀ (hlu : B₂.aL u = B₁.aR p₂) (hru : B₂.aR u = w),
            B₂.actR u k hru = B₂.actR q₂ k hw2 := by rintro u rfl _ _; rfl
        exact ha _ hq (by rw [hq]; exact h2.symm) _
      · have hw2 : ¬ (B₂.aR q₂ = w) := fun hh => hw (hR_eq.trans hh)
        rw [dif_neg hw, dif_neg hw2]
        exact Quotient.sound ⟨h, hp, hq⟩) p
  exact
    { P := Quotient (compSetoid B₁ B₂)
      aL := aL_fn
      aR := aR_fn
      actL := fun g p _ => actL_fn g p
      actR := fun p k _ => actR_fn p k
      aL_actL := fun g p hp => by
        induction p using Quotient.inductionOn with | h a =>
        change aL_fn (if h : B₁.aL a.1.1 = _ then _ else _) = _
        have hp' : B₁.aL a.1.1 = _ := hp
        rw [dif_pos hp']; exact B₁.aL_actL g a.1.1 hp'
      aR_actL := fun g p hp => by
        induction p using Quotient.inductionOn with | h a =>
        change aR_fn (if h : B₁.aL a.1.1 = _ then _ else _) = _
        have hp' : B₁.aL a.1.1 = _ := hp
        rw [dif_pos hp']; rfl
      aL_actR := fun p k hp => by
        induction p using Quotient.inductionOn with | h a =>
        change aL_fn (if h : B₂.aR a.1.2 = _ then _ else _) = _
        have hp' : B₂.aR a.1.2 = _ := hp
        rw [dif_pos hp']; rfl
      aR_actR := fun p k hp => by
        induction p using Quotient.inductionOn with | h a =>
        change aR_fn (if h : B₂.aR a.1.2 = _ then _ else _) = _
        have hp' : B₂.aR a.1.2 = _ := hp
        rw [dif_pos hp']; exact B₂.aR_actR a.1.2 k hp'
      actL_id := fun p => by
        induction p using Quotient.inductionOn with | h a =>
        change (if h : B₁.aL a.1.1 = B₁.aL a.1.1 then _ else _) = _
        rw [dif_pos rfl]
        apply congrArg mkQ; apply Subtype.ext; apply Prod.ext
        · exact B₁.actL_id a.1.1
        · rfl
      actR_id := fun p => by
        induction p using Quotient.inductionOn with | h a =>
        change (if h : B₂.aR a.1.2 = B₂.aR a.1.2 then _ else _) = _
        rw [dif_pos rfl]
        apply congrArg mkQ; apply Subtype.ext; apply Prod.ext
        · rfl
        · exact B₂.actR_id a.1.2
      actL_comp := fun g₁ g₂ p hp => by
        induction p using Quotient.inductionOn with | h a =>
        change actL_fn g₂ (if h : B₁.aL a.1.1 = _ then _ else _) =
          if h : B₁.aL a.1.1 = _ then _ else _
        have hp' : B₁.aL a.1.1 = _ := hp
        rw [dif_pos hp', dif_pos hp']
        change (if h : B₁.aL (B₁.actL g₁ a.1.1 hp') = _ then _ else _) = _
        rw [dif_pos (B₁.aL_actL g₁ a.1.1 hp')]
        apply congrArg mkQ; apply Subtype.ext; apply Prod.ext
        · exact B₁.actL_comp g₁ g₂ a.1.1 hp'
        · rfl
      actR_comp := fun p k₁ k₂ hp => by
        induction p using Quotient.inductionOn with | h a =>
        change actR_fn (if h : B₂.aR a.1.2 = _ then _ else _) k₂ =
          if h : B₂.aR a.1.2 = _ then _ else _
        have hp' : B₂.aR a.1.2 = _ := hp
        rw [dif_pos hp', dif_pos hp']
        change (if h : B₂.aR (B₂.actR a.1.2 k₁ hp') = _ then _ else _) = _
        rw [dif_pos (B₂.aR_actR a.1.2 k₁ hp')]
        apply congrArg mkQ; apply Subtype.ext; apply Prod.ext
        · rfl
        · exact B₂.actR_comp a.1.2 k₁ k₂ hp'
      comm := fun g p k hL hR => by
        induction p using Quotient.inductionOn with | h a =>
        change actR_fn (if h : B₁.aL a.1.1 = _ then _ else _) k =
          actL_fn g (if h : B₂.aR a.1.2 = _ then _ else _)
        have hL' : B₁.aL a.1.1 = _ := hL
        have hR' : B₂.aR a.1.2 = _ := hR
        rw [dif_pos hL', dif_pos hR']
        change (if h : B₂.aR a.1.2 = _ then _ else _) =
          if h : B₁.aL a.1.1 = _ then _ else _
        rw [dif_pos hR', dif_pos hL']
      surjL := fun x => by
        rcases B₁.surjL x with ⟨p, hp⟩
        rcases B₂.surjL (B₁.aR p) with ⟨q, hq⟩
        exact ⟨mkQ ⟨(p, q), hq.symm⟩, hp⟩
      transR := fun u v huv => by
        induction u using Quotient.inductionOn with | h a =>
        induction v using Quotient.inductionOn with | h b =>
        rcases a with ⟨⟨p₁, q₁⟩, h1⟩; rcases b with ⟨⟨p₂, q₂⟩, h2⟩
        dsimp only at huv h1 h2
        rcases B₁.transR p₁ p₂ huv with ⟨h, hh, hh_uniq⟩
        let q₁' := B₂.actL h q₁ h1.symm
        have hq₁'_L : B₂.aL q₁' = B₂.aL q₂ :=
          (B₂.aL_actL h q₁ h1.symm).trans
            ((B₁.aR_actR p₁ h rfl).symm.trans ((congrArg B₁.aR hh).trans h2))
        rcases B₂.transR q₁' q₂ hq₁'_L with ⟨k₀, hk₀, hk₀_uniq⟩
        have hRq : B₂.aR q₁ = B₂.aR q₁' := (B₂.aR_actL h q₁ h1.symm).symm
        let k : B₂.aR q₁ ⟶ B₂.aR q₂ := eqToHom hRq ≫ k₀
        refine ⟨k, ?_, ?_⟩
        · change (if hr : B₂.aR q₁ = B₂.aR q₁ then _ else _) = _
          rw [dif_pos rfl]
          apply Quotient.sound
          refine ⟨h, hh, ?_⟩
          dsimp only
          have hcomm := (B₂.comm h q₁ (show B₂.aR q₁ ⟶ B₂.aR q₂ from k) h1.symm rfl).symm
          exact hcomm.trans (by
            have hs : B₂.actR q₁' k hRq.symm = B₂.actR q₁' k₀ rfl := by
              have hkdef : k = eqToHom hRq ≫ k₀ := rfl
              rw [hkdef, ← B₂.actR_comp]
              have ha : ∀ (u : B₂.P), u = q₁' → ∀ (hr : B₂.aR u = B₂.aR q₁'),
                  B₂.actR u k₀ hr = B₂.actR q₁' k₀ rfl := by rintro u rfl hr; rfl
              exact ha _ (actR_eqToHom B₂ q₁' hRq.symm hRq) _
            have ha2 : ∀ (u : B₂.P), u = q₁' → ∀ (hr : B₂.aR u = B₂.aR q₁),
                B₂.actR u k hr = B₂.actR q₁' k hRq.symm := by rintro u rfl hr; rfl
            exact (ha2 _ rfl _).trans (hs.trans hk₀))
        · intro (k' : B₂.aR q₁ ⟶ B₂.aR q₂) hk'
          change (if hr : B₂.aR q₁ = B₂.aR q₁ then _ else _) = _ at hk'
          rw [dif_pos rfl] at hk'
          rcases Quotient.exact hk' with ⟨h', hp', hq'⟩
          dsimp only at hp' hq'
          have hheq : h' = h := hh_uniq h' hp'
          subst hheq
          have hk0_eq : eqToHom hRq.symm ≫ k' = k₀ := by
            apply hk₀_uniq
            rw [← B₂.actR_comp]
            have hs : B₂.actR (B₂.actR q₁' (eqToHom hRq.symm) rfl) k' (B₂.aR_actR _ _ _) =
                B₂.actR q₁' k' hRq.symm := by
              have haux : ∀ (u : B₂.P), u = q₁' → ∀ (hr : B₂.aR u = B₂.aR q₁),
                  B₂.actR u k' hr = B₂.actR q₁' k' hRq.symm := by rintro u rfl hr; rfl
              exact haux _ (actR_eqToHom B₂ q₁' rfl hRq.symm) _
            exact hs.trans ((B₂.comm h' q₁ k' h1.symm rfl).trans hq')
          have hkdef : k = eqToHom hRq ≫ k₀ := rfl
          rw [hkdef, ← hk0_eq, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] }

theorem main : (∀ {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H] (F₁ F₂ : G ⥤ H), Nonempty (F₁ ≅ F₂) ↔ BibundleIso (bun F₁) (bun F₂)) ∧ (∀ {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H] (B : PrinBibundle G H), ∃ F : G ⥤ H, BibundleIso (bun F) B) ∧ (∀ {G H K : Type u} [Groupoid.{v} G] [Groupoid.{v} H] [Groupoid.{v} K] (F : G ⥤ H) (E : H ⥤ K), BibundleIso (bun (F ⋙ E)) (compBibundle (bun F) (bun E))) := by sorry

end OMA.S_mo_83256
