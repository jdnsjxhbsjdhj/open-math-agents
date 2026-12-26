import Mathlib

/-!
# The controlling Lie algebra of deformations of an A-infinity algebra

Source: https://mathoverflow.net/questions/342667
Credit: @Kay0k1

V is the free module on a homogeneous basis B with a parity p (read V as the suspension of the
algebra), and Chains is the tensor coalgebra of V, spanned by words in B. A cochain f is the
family of Taylor coefficients of an operation, of every arity including zero. It is odd when it
reverses parity. D f is the coderivation of the tensor coalgebra that applies f to every
consecutive subword, with the Koszul sign of the prefix. E g does the same without signs.
An A-infinity structure (possibly curved) is an odd cochain m with D m squared equal to zero.

The theorem states that for odd cochains:
(1) D f composed with D f equals the coderivation E (comp f f);
(2) D f squares to zero if and only if the Stasheff expression comp f f vanishes;
(3) if m is an A-infinity structure then m + mu is one if and only if mu satisfies the
    Maurer-Cartan equation  [m, mu] + comp mu mu = 0, with [m, mu] = comp m mu + comp mu m,
    and the differential X -> [D m, X] squares to zero.
So deformations of m are Maurer-Cartan elements of the dg Lie algebra of coderivations (Hochschild
cochains with the Gerstenhaber bracket): an L-infinity algebra with no brackets of arity above two.

Scope: the A-infinity half of the question, with Z/2 grading and free underlying module. The
L-infinity case (symmetric coalgebra), Z-gradings and gauge equivalence are not treated.
-/

namespace OMA.S_mo_342667

noncomputable section

variable {k B : Type} [CommRing k]

/-- Koszul sign of a basis letter. -/
def sgn (p : B → Bool) (b : B) : k := if p b then -1 else 1

/-- Koszul sign of a word. -/
def sg (p : B → Bool) (w : List B) : k := (w.map (sgn (k := k) p)).prod

/-- Prepend a letter to every word. -/
def pre (b : B) : (List B →₀ k) →ₗ[k] (List B →₀ k) := Finsupp.lmapDomain k k (List.cons b)

/-- Prepend a vector of V to every word. -/
def app : (B →₀ k) →ₗ[k] ((List B →₀ k) →ₗ[k] (List B →₀ k)) :=
  Finsupp.linearCombination k (fun b => pre b)

/-- Apply a cochain to every initial subword. -/
def head : (List B → (B →₀ k)) → List B → (List B →₀ k)
  | h, [] => app (h []) (Finsupp.single [] 1)
  | h, b :: t => app (h []) (Finsupp.single (b :: t) 1) + head (fun m => h (b :: m)) t

/-- The odd coderivation with Taylor coefficients f, on basis words. -/
def Dw (p : B → Bool) (f : List B → (B →₀ k)) : List B → (List B →₀ k)
  | [] => head f []
  | b :: t => head f (b :: t) + sgn (k := k) p b • pre b (Dw p f t)

/-- The even coderivation with Taylor coefficients g, on basis words. -/
def Ew (g : List B → (B →₀ k)) : List B → (List B →₀ k)
  | [] => head g []
  | b :: t => head g (b :: t) + pre b (Ew g t)

def D (p : B → Bool) (f : List B → (B →₀ k)) : (List B →₀ k) →ₗ[k] (List B →₀ k) :=
  Finsupp.linearCombination k (Dw p f)

def E (g : List B → (B →₀ k)) : (List B →₀ k) →ₗ[k] (List B →₀ k) :=
  Finsupp.linearCombination k (Ew g)

/-- Gerstenhaber composition: the sum of f with g inserted at every position, with signs. -/
def comp (p : B → Bool) (f g : List B → (B →₀ k)) : List B → (B →₀ k) :=
  fun w => Finsupp.linearCombination k f (Dw p g w)

/-- A cochain is odd when its output has parity opposite to that of its input word. -/
def Odd1 (p : B → Bool) (f : List B → (B →₀ k)) : Prop :=
  ∀ w x, f w x ≠ 0 → sgn (k := k) p x = - sg p w

end

theorem main :
    ∀ (k B : Type) [CommRing k] (p : B → Bool),
      (∀ f : List B → (B →₀ k), Odd1 p f → D p f ∘ₗ D p f = E (comp p f f)) ∧
      (∀ f : List B → (B →₀ k), Odd1 p f →
        (D p f ∘ₗ D p f = 0 ↔ ∀ w, comp p f f w = 0)) ∧
      (∀ m μ : List B → (B →₀ k), Odd1 p m → Odd1 p μ → D p m ∘ₗ D p m = 0 →
        (D p (m + μ) ∘ₗ D p (m + μ) = 0 ↔
          ∀ w, (comp p m μ w + comp p μ m w) + comp p μ μ w = 0) ∧
        D p m ∘ₗ D p μ + D p μ ∘ₗ D p m = E (comp p m μ + comp p μ m) ∧
        (∀ X : (List B →₀ k) →ₗ[k] (List B →₀ k),
          D p m ∘ₗ (D p m ∘ₗ X + X ∘ₗ D p m) - (D p m ∘ₗ X + X ∘ₗ D p m) ∘ₗ D p m = 0)) := by
  sorry

end OMA.S_mo_342667
