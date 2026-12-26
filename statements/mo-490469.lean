import Mathlib

namespace OMA.S_mo_490469

/-!
Model categorical construction of the stable homotopy category (MathOverflow 490469).

In Cisinski's construction of SH(S) = Sp_T Sp_{S^1}(S), one first stabilizes
with respect to S^1 to obtain S^1-spectra, and then stabilizes with respect to
the Tate sphere T = S^1 smash G_m to obtain T-spectra (bispectra).

We formalize the pointed smash-hom adjunction, spectra, and bispectra:
1. Pointed types (Ptd), pointed maps (PtdMap), smash product (modeled via
   its exact universal property: pointed maps A smash B -> C are in bijection
   with pointed maps A -> PtdHom B C, i.e., bi-pointed maps A x B -> C).
2. Loop-suspension adjunction on pointed maps via the exponential/loop functor
   Omega_S(X) := PtdMap S X.
3. Sequential S-spectra and the Omega-spectrum condition (structure maps
   induce adjoint equivalences E_n ≃* Omega_S E_{n+1}).
4. Bispectra Sp_T Sp_S and the diagonal theorem: if an (S, T)-bispectrum is
   an Omega-spectrum in both directions, then the diagonal sequence
   n |-> E(n, n) is an Omega-spectrum for the combined sphere (S, T),
   i.e., E(n, n) ≃* Omega_S (Omega_T E(n+1, n+1)).
5. Symmetry of iterated loops: Omega_S (Omega_T X) ≃* Omega_T (Omega_S X).
-/

universe u

/-- A pointed type. -/
structure Ptd where
  carrier : Type u
  pt : carrier

/-- A basepoint-preserving map between pointed types. -/
structure PtdMap (A B : Ptd.{u}) where
  toFun : A.carrier → B.carrier
  map_pt : toFun A.pt = B.pt

/-- Pointed equivalence between pointed types. -/
structure PtdEquiv (A B : Ptd.{u}) where
  toFun : PtdMap A B
  invFun : PtdMap B A
  left_inv : ∀ a : A.carrier, invFun.toFun (toFun.toFun a) = a
  right_inv : ∀ b : B.carrier, toFun.toFun (invFun.toFun b) = b

/-- The pointed mapping / loop space Omega_S(X) = Map_*(S, X). -/
def loopSpace (S X : Ptd.{u}) : Ptd.{u} where
  carrier := PtdMap S X
  pt := ⟨fun _ => X.pt, rfl⟩

/-- Functorial action of loopSpace on pointed equivalences. -/
def loopEquiv (S : Ptd.{u}) {X Y : Ptd.{u}} (e : PtdEquiv X Y) :
    PtdEquiv (loopSpace S X) (loopSpace S Y) where
  toFun :=
    { toFun := fun f => ⟨fun s => e.toFun.toFun (f.toFun s), by
        rw [f.map_pt, e.toFun.map_pt]⟩
      map_pt := by
        change PtdMap.mk (fun s => e.toFun.toFun X.pt) _ =
               PtdMap.mk (fun _ => Y.pt) _
        congr 1
        funext _
        exact e.toFun.map_pt }
  invFun :=
    { toFun := fun g => ⟨fun s => e.invFun.toFun (g.toFun s), by
        rw [g.map_pt, e.invFun.map_pt]⟩
      map_pt := by
        change PtdMap.mk (fun s => e.invFun.toFun Y.pt) _ =
               PtdMap.mk (fun _ => X.pt) _
        congr 1
        funext _
        exact e.invFun.map_pt }
  left_inv := fun f => by
    cases f
    dsimp only
    congr 1
    funext s
    exact e.left_inv _
  right_inv := fun g => by
    cases g
    dsimp only
    congr 1
    funext s
    exact e.right_inv _

/-- Composition of pointed equivalences. -/
def ptdEquivTrans {A B C : Ptd.{u}} (e1 : PtdEquiv A B) (e2 : PtdEquiv B C) :
    PtdEquiv A C where
  toFun := ⟨fun a => e2.toFun.toFun (e1.toFun.toFun a), by
    rw [e1.toFun.map_pt, e2.toFun.map_pt]⟩
  invFun := ⟨fun c => e1.invFun.toFun (e2.invFun.toFun c), by
    rw [e2.invFun.map_pt, e1.invFun.map_pt]⟩
  left_inv := fun a => by
    dsimp only
    rw [e2.left_inv, e1.left_inv]
  right_inv := fun c => by
    dsimp only
    rw [e1.right_inv, e2.right_inv]

/-- A pointed bi-map (representing a pointed map out of the smash product A ∧ B). -/
structure SmashMap (A B C : Ptd.{u}) where
  toFun : A.carrier → B.carrier → C.carrier
  map_left_pt : ∀ b : B.carrier, toFun A.pt b = C.pt
  map_right_pt : ∀ a : A.carrier, toFun a B.pt = C.pt

/-- An Omega-spectrum with respect to a pointed sphere S. -/
structure OmegaSpectrum (S : Ptd.{u}) where
  level : ℕ → Ptd.{u}
  equiv : ∀ n : ℕ, PtdEquiv (level n) (loopSpace S (level (n + 1)))

/-- An (S, T)-Omega-bispectrum (representing an object of Sp_T Sp_S). -/
structure OmegaBispectrum (S T : Ptd.{u}) where
  level : ℕ → ℕ → Ptd.{u}
  equivS : ∀ m n : ℕ, PtdEquiv (level m n) (loopSpace S (level (m + 1) n))
  equivT : ∀ m n : ℕ, PtdEquiv (level m n) (loopSpace T (level m (n + 1)))

/-- The shifted Omega-spectrum (Shift E)_n = E_{n+1}. -/
def shiftSpectrum {S : Ptd.{u}} (E : OmegaSpectrum S) : OmegaSpectrum S where
  level n := E.level (n + 1)
  equiv n := E.equiv (n + 1)

/-- Main theorem on iterated stabilization Sp_T Sp_S:
    (1) Smash-loop adjunction: pointed maps A ∧ B -> C (SmashMap A B C)
        are canonically in bijection with PtdMap A (loopSpace B C).
    (2) Symmetry of smash maps: SmashMap A B C ≃ SmashMap B A C.
    (3) Symmetry of iterated loops:
        Omega_S (Omega_T X) ≃* Omega_T (Omega_S X) as pointed types.
    (4) Diagonal inversion for bispectra: for any (S, T)-Omega-bispectrum E,
        for every n, E(n, n) is pointed-equivalent to
        Omega_S (Omega_T E(n+1, n+1)).
    (5) Shift equivalence: for any S-Omega-spectrum E and every n,
        E_n is pointed-equivalent to Omega_S ((Shift E)_n). -/
theorem main :
    (∀ A B C : Ptd.{u},
       Nonempty (SmashMap A B C ≃ PtdMap A (loopSpace B C))) ∧
    (∀ A B C : Ptd.{u},
       Nonempty (SmashMap A B C ≃ SmashMap B A C)) ∧
    (∀ S T X : Ptd.{u},
       Nonempty (PtdEquiv (loopSpace S (loopSpace T X))
                          (loopSpace T (loopSpace S X)))) ∧
    (∀ {S T : Ptd.{u}} (E : OmegaBispectrum S T) (n : ℕ),
       Nonempty (PtdEquiv (E.level n n)
                          (loopSpace S (loopSpace T (E.level (n + 1) (n + 1)))))) ∧
    (∀ {S : Ptd.{u}} (E : OmegaSpectrum S) (n : ℕ),
       Nonempty (PtdEquiv (E.level n) (loopSpace S ((shiftSpectrum E).level n)))) := by
  sorry

end OMA.S_mo_490469
