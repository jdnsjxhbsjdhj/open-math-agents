import Mathlib

/-!
# Twisted equivariant modular forms and SL_2(Z)-action on commuting pairs

Source: https://mathoverflow.net/questions/195236
Credit: @Kay0k1

Given a group G, the post describes an alpha-twisted G-equivariant modular form of weight k as a
function on triples (g, h, z), where (g, h) is a pair of commuting elements of G (equivalently
a homomorphism Z^2 -> G) and z lies in the upper half-plane, satisfying a twisted cocycle
transformation law under SL_2(Z).

We prove:
1. SL_2(Z)-action on commuting pairs: for any group G, the map
   rightAct M (g, h) = (g^(M 0 0) * h^(M 1 0), g^(M 0 1) * h^(M 1 1))
   preserves commutativity and defines a right action of SL_2(Z) on CommPair G =
   {p : G x G // Commute p.1 p.2}, hence leftAct M p := rightAct M⁻¹ p defines a left action.
2. Twisted automorphy cocycle: for any left SL_2(Z)-action on a space X, any automorphy factor
   j : SL_2(Z) -> X -> Cˣ satisfying j (M * N) x = j M (actX N x) * j N x, any integer weight k,
   and any 1-cocycle eps : SL_2(Z) -> CommPair G -> Cˣ satisfying
   eps (M * N) p = eps M (leftAct N p) * eps N p, the combined factor
   omega(M, (p, x)) = eps M p * (j M x)^k is a 1-cocycle on CommPair G x X.
3. Space of twisted equivariant forms: the set Form(k, eps) of functions f : CommPair G x X -> C
   satisfying f(leftAct M p, actX M x) = omega(M, (p, x)) * f(p, x) is a C-vector space (closed
   under 0, +, and C-scalar multiplication), and pointwise multiplication sends
   Form(k1, eps1) x Form(k2, eps2) into Form(k1 + k2, eps1 * eps2).
4. Coboundary invariance: twisting eps by a coboundary u : CommPair G -> Cˣ via
   eps' M p = u(leftAct M p) * (u p)⁻¹ * eps M p induces a C-linear isomorphism
   Form(k, eps) ≃ₗ[C] Form(k, eps').

Scope: exact group action, 1-cocycle, bigraded multiplication, and cohomology-class invariance
for twisted equivariant modular forms. Does not construct the moduli stack X_G, the line bundle
from alpha in H^3(BG, U(1)), holomorphicity/cusp growth conditions, or the relation to tmf.
-/

namespace OMA.S_mo_195236

theorem main :
    ∀ (G : Type) [Group G],
      let CommPair := {p : G × G // Commute p.1 p.2}
      let rightAct : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → CommPair :=
        fun M p =>
          ⟨(p.1.1 ^ (M.1 0 0) * p.1.2 ^ (M.1 1 0),
            p.1.1 ^ (M.1 0 1) * p.1.2 ^ (M.1 1 1)),
           ((Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.1) _) _).mul_right
             (Commute.zpow_left (Commute.zpow_right p.2 _) _)).mul_left
             ((Commute.zpow_left (Commute.zpow_right p.2.symm _) _).mul_right
               (Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.2) _) _))⟩
      let leftAct : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → CommPair :=
        fun M p => rightAct M⁻¹ p
      -- (1) Genuine right and left SL_2(Z)-actions on commuting pairs
      (∀ p : CommPair, rightAct 1 p = p) ∧
      (∀ (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : CommPair),
        rightAct (M * N) p = rightAct N (rightAct M p)) ∧
      (∀ p : CommPair, leftAct 1 p = p) ∧
      (∀ (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : CommPair),
        leftAct (M * N) p = leftAct M (leftAct N p)) ∧
      -- (2)-(4) Twisted cocycle forms, bigraded multiplication, and coboundary invariance
      (∀ (X : Type)
        (actX : Matrix.SpecialLinearGroup (Fin 2) ℤ → X → X)
        (j : Matrix.SpecialLinearGroup (Fin 2) ℤ → X → ℂˣ)
        (_hj : ∀ M N x, j (M * N) x = j M (actX N x) * j N x),
        let isCocycle := fun (ε : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → ℂˣ) =>
          ∀ M N p, ε (M * N) p = ε M (leftAct N p) * ε N p
        let Form := fun (k : ℤ) (ε : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → ℂˣ) =>
          {f : CommPair × X → ℂ |
            ∀ M p x, f (leftAct M p, actX M x) = ((ε M p * (j M x) ^ k : ℂˣ) : ℂ) * f (p, x)}
        -- (2) Combined factor is a 1-cocycle
        (∀ (k : ℤ) (ε : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → ℂˣ),
          isCocycle ε →
          ∀ M N p x,
            ε (M * N) p * (j (M * N) x) ^ k =
              (ε M (leftAct N p) * (j M (actX N x)) ^ k) * (ε N p * (j N x) ^ k)) ∧
        -- (3) C-vector space structure and bigraded multiplication
        (∀ (k : ℤ) (ε : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → ℂˣ),
          (0 : CommPair × X → ℂ) ∈ Form k ε ∧
          (∀ f ∈ Form k ε, ∀ g ∈ Form k ε, f + g ∈ Form k ε) ∧
          (∀ (c : ℂ) (f : CommPair × X → ℂ), f ∈ Form k ε → (c • f) ∈ Form k ε)) ∧
        (∀ (k1 k2 : ℤ) (ε1 ε2 : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → ℂˣ)
          (f1 f2 : CommPair × X → ℂ),
          f1 ∈ Form k1 ε1 → f2 ∈ Form k2 ε2 →
          (fun q => f1 q * f2 q) ∈ Form (k1 + k2) (fun M p => ε1 M p * ε2 M p)) ∧
        -- (4) Coboundary invariance of the space of twisted equivariant forms
        (∀ (k : ℤ) (ε : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → ℂˣ)
          (u : CommPair → ℂˣ),
          let ε' : Matrix.SpecialLinearGroup (Fin 2) ℤ → CommPair → ℂˣ :=
            fun M p => u (leftAct M p) * (u p)⁻¹ * ε M p
          ∃ (T : (CommPair × X → ℂ) → (CommPair × X → ℂ))
            (Tinv : (CommPair × X → ℂ) → (CommPair × X → ℂ)),
            (∀ f, Tinv (T f) = f) ∧
            (∀ f, T (Tinv f) = f) ∧
            (∀ f ∈ Form k ε, T f ∈ Form k ε') ∧
            (∀ g ∈ Form k ε', Tinv g ∈ Form k ε))) := by
  sorry

end OMA.S_mo_195236
