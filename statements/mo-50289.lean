import Mathlib

/-!
Source: https://mathoverflow.net/questions/50289
Credit: @Kay0k1

Algebraic core of Schlessinger's criterion for deformation functors Def(A, alpha)
of an abelian variety A with CM action alpha : O_L -> End(A) over Artinian
local rings C_k:
1. Canonical k-vector space structure on the tangent space t_F = F(k[e]/(e^2))
   for any covariant functor F from finite-dimensional commutative k-algebras
   to sets satisfying F(k) = {pt} and the Schlessinger pullback condition
   F(k[e_1, e_2]/(e_i e_j)) ≃ F(k[e]/(e^2)) × F(k[e]/(e^2)): addition is
   induced by the fold map (e_1, e_2) |-> (e, e) and scalar multiplication by
   e |-> c * e, satisfying all abelian group and k-module axioms.
2. Uniqueness (injectivity / subfunctor property) of CM endomorphism lifts:
   given a reduction map rho : End_R -> End_k that is injective (rigidity of
   homomorphisms of abelian schemes over Artinian local rings), any two lifts
   alpha_1, alpha_2 : O_L -> End_R of the same alpha : O_L -> End_k are equal.
-/

namespace OMA.S_mo_50289

abbrev DualNum (k : Type*) := k × k

abbrev DualPair (k : Type*) := k × k × k

def dualScale {k : Type*} [Field k] (c : k) (x : DualNum k) : DualNum k :=
  (x.1, c * x.2)

def dualAdd (k : Type*) [Add k] (x : DualPair k) : DualNum k :=
  (x.1, x.2.1 + x.2.2)

def dualSwap (k : Type*) (x : DualPair k) : DualPair k :=
  (x.1, x.2.2, x.2.1)

def dualZero {k : Type*} [Zero k] : DualNum k → DualNum k :=
  fun x => (x.1, 0)

def dualDiag {k : Type*} (x : DualNum k) : DualPair k :=
  (x.1, x.2, x.2)

def dualProj1 {k : Type*} (x : DualPair k) : DualNum k := (x.1, x.2.1)
def dualProj2 {k : Type*} (x : DualPair k) : DualNum k := (x.1, x.2.2)

def dualIn1 {k : Type*} [Zero k] (x : DualNum k) : DualPair k := (x.1, x.2, 0)
def dualIn2 {k : Type*} [Zero k] (x : DualNum k) : DualPair k := (x.1, 0, x.2)

theorem main :
  (∀ {k : Type*} [Field k] (T : Type*) (T2 : Type*)
    (base : T)
    (hmap_scale : k → T → T)
    (hmap_add : T2 → T)
    (pairEq : T2 ≃ T × T)
    (h_scale_one : ∀ t, hmap_scale 1 t = t)
    (h_scale_zero : ∀ t, hmap_scale 0 t = base)
    (h_scale_mul : ∀ a b t, hmap_scale (a * b) t = hmap_scale a (hmap_scale b t))
    (h_add_zero_r : ∀ t, hmap_add (pairEq.symm (t, base)) = t)
    (h_add_zero_l : ∀ t, hmap_add (pairEq.symm (base, t)) = t)
    (h_add_comm : ∀ s t, hmap_add (pairEq.symm (s, t)) = hmap_add (pairEq.symm (t, s)))
    (h_add_assoc : ∀ r s t,
      hmap_add (pairEq.symm (hmap_add (pairEq.symm (r, s)), t)) =
      hmap_add (pairEq.symm (r, hmap_add (pairEq.symm (s, t)))))
    (h_smul_add : ∀ c s t,
      hmap_scale c (hmap_add (pairEq.symm (s, t))) =
      hmap_add (pairEq.symm (hmap_scale c s, hmap_scale c t)))
    (h_add_smul : ∀ a b t,
      hmap_scale (a + b) t =
      hmap_add (pairEq.symm (hmap_scale a t, hmap_scale b t))),
    ∃ (_ : AddCommGroup T), ∃ (_ : Module k T),
      (∀ s t, s + t = hmap_add (pairEq.symm (s, t))) ∧
      (∀ c t, c • t = hmap_scale c t)) ∧
  (∀ {OL EndR Endk : Type*} [Ring OL] [Ring EndR] [Ring Endk]
    (red : EndR →+* Endk) (hred : Function.Injective red)
    (α₁ α₂ : OL →+* EndR),
    red.comp α₁ = red.comp α₂ → α₁ = α₂) := by
  sorry

end OMA.S_mo_50289
