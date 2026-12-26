import Mathlib

/-!
MathOverflow 235108: does the coefficient Bockstein
H^p(X; pi_q E tensor R/Z) → H^(p+1)(X; pi_q E) define a morphism of Atiyah-Hirzebruch spectral
sequences?

Algebraic model: the cofibre sequence E → E tensor R → E tensor R/Z is replaced by a strict short
exact sequence 0 → A → B → C → 0 of filtered differential groups whose differential raises the
filtration by one (as for the skeletal filtration; the first page of each is then its associated
graded complex). E S r p is the usual page: cycles modulo boundaries at stage r.

Proved, for every r at least 2:
1. the differentials d_r exist and are unique with the usual formula on representatives, and the
   page r+1 is the homology of page r (kernel and image described on representatives);
2. there is a unique homomorphism delta_r : E_r^p(C) → E_r^(p+1)(A) given by the snake recipe:
   lift c to b of the same filtration, lift D c to b' of filtration p+r, and take D b - b';
3. delta_r anticommutes with d_r;
4. delta_(r+1) is induced by delta_r.
So the Bockstein, which raises the filtration by one, is a morphism of spectral sequences up to the
usual sign, on every page from the second on. For r = 2 it is the connecting map of the first pages.

Not proved: that the topological spectral sequences arise from such a filtered model (true spectra
give an exact couple, not a filtered complex) and the comparison with the map of spectra beta.
-/

namespace OMA.S_mo_235108

/-- A filtered differential group whose differential raises the filtration by one. -/
structure FD (M : Type) [AddCommGroup M] where
  D : M →+ M
  F : ℤ → AddSubgroup M
  D_sq : ∀ x, D (D x) = 0
  anti : ∀ p, F (p + 1) ≤ F p
  raise : ∀ p, ∀ x ∈ F p, D x ∈ F (p + 1)

/-- Elements of filtration p whose differential has filtration p + r. -/
def Z {M : Type} [AddCommGroup M] (S : FD M) (r p : ℤ) : AddSubgroup M :=
  S.F p ⊓ (S.F (p + r)).comap S.D

/-- Elements that are zero on page r in filtration p. -/
def Bd {M : Type} [AddCommGroup M] (S : FD M) (r p : ℤ) : AddSubgroup M :=
  Z S (r - 1) (p + 1) ⊔ (Z S (r - 1) (p - r + 1)).map S.D

/-- The page r of the spectral sequence in filtration p. -/
abbrev E {M : Type} [AddCommGroup M] (S : FD M) (r p : ℤ) : Type :=
  Z S r p ⧸ (Bd S r p).addSubgroupOf (Z S r p)

/-- Class of an element on page r. -/
def cl {M : Type} [AddCommGroup M] (S : FD M) (r p : ℤ) (x : M) (hx : x ∈ Z S r p) : E S r p :=
  QuotientAddGroup.mk ⟨x, hx⟩

/-- d is the differential of page r, from filtration p to filtration p'. -/
def IsDiff {M : Type} [AddCommGroup M] (S : FD M) (r p p' : ℤ) (d : E S r p →+ E S r p') : Prop :=
  ∀ x hx hx', d (cl S r p x hx) = cl S r p' (S.D x) hx'

/-- Strict short exact sequence of filtered differential groups. -/
structure SES {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (SA : FD A) (SB : FD B) (SC : FD C) where
  i : A →+ B
  q : B →+ C
  i_inj : Function.Injective i
  exact : ∀ b, q b = 0 ↔ ∃ a, i a = b
  i_D : ∀ a, i (SA.D a) = SB.D (i a)
  q_D : ∀ b, q (SB.D b) = SC.D (q b)
  i_F : ∀ p a, i a ∈ SB.F p ↔ a ∈ SA.F p
  q_F : ∀ p, ∀ b ∈ SB.F p, q b ∈ SC.F p
  lift : ∀ p, ∀ c ∈ SC.F p, ∃ b ∈ SB.F p, q b = c

/-- delta is the Bockstein on page r, computed by the snake recipe. -/
def IsBock {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {SA : FD A} {SB : FD B} {SC : FD C} (T : SES SA SB SC) (r p p' : ℤ)
    (δ : E SC r p →+ E SA r p') : Prop :=
  ∀ (a : A) (b b' : B), b ∈ SB.F p → b' ∈ SB.F (p + r) → T.i a = SB.D b - b' →
    ∀ hc ha, δ (cl SC r p (T.q b) hc) = cl SA r p' a ha

theorem main :
    (∀ (M : Type) [AddCommGroup M] (S : FD M) (r p : ℤ), 2 ≤ r →
      (∃! d : E S r p →+ E S r (p + r), IsDiff S r p (p + r) d) ∧
      (∀ d : E S r p →+ E S r (p + r), IsDiff S r p (p + r) d → ∀ x hx,
        (d (cl S r p x hx) = 0 ↔
          ∃ z, z ∈ Z S (r + 1) p ∧ ∃ hz, cl S r p z hz = cl S r p x hx)) ∧
      (∀ d : E S r (p - r) →+ E S r p, IsDiff S r (p - r) p d → ∀ z hz hz',
        (cl S (r + 1) p z hz = 0 ↔ ∃ y, d y = cl S r p z hz'))) ∧
    (∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (SA : FD A) (SB : FD B) (SC : FD C) (T : SES SA SB SC) (r p : ℤ), 2 ≤ r →
      (∃! δ : E SC r p →+ E SA r (p + 1), IsBock T r p (p + 1) δ) ∧
      (∀ (dC : E SC r p →+ E SC r (p + r)) (dA : E SA r (p + 1) →+ E SA r (p + r + 1))
        (δ : E SC r p →+ E SA r (p + 1)) (δ' : E SC r (p + r) →+ E SA r (p + r + 1)),
        IsDiff SC r p (p + r) dC → IsDiff SA r (p + 1) (p + r + 1) dA →
        IsBock T r p (p + 1) δ → IsBock T r (p + r) (p + r + 1) δ' →
        ∀ x, δ' (dC x) = - dA (δ x)) ∧
      (∀ (δ : E SC r p →+ E SA r (p + 1)) (δ₁ : E SC (r + 1) p →+ E SA (r + 1) (p + 1)),
        IsBock T r p (p + 1) δ → IsBock T (r + 1) p (p + 1) δ₁ → ∀ c hc hc',
        ∃ a ha ha', δ₁ (cl SC (r + 1) p c hc) = cl SA (r + 1) (p + 1) a ha ∧
          δ (cl SC r p c hc') = cl SA r (p + 1) a ha')) := by
  sorry

end OMA.S_mo_235108
