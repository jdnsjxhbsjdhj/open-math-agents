import Mathlib

/-!
Source: https://mathoverflow.net/questions/492771
Credit: @Kay0k1

Combinatorial and algebraic model of Cerf's theorem on handle decompositions
of compact smooth manifolds:
1. On handle-count vectors h : Fin (n + 1) -> Nat with n >= 1, define the
   elementary Cerf moves (handle creation adding +1 to h_k and h_{k+1},
   handle cancellation subtracting 1 from both, and handle slide preserving h)
   and the Euler characteristic chi(h) = sum_{k=0}^n (-1)^k h_k. Then two
   handle vectors are connected by a finite sequence of Cerf moves if and
   only if they have the same Euler characteristic.
2. On the free Z-chain complex C_a -> C_b -> C_c with boundary maps d_1, d_2
   satisfying d_2 o d_1 = 0, an elementary handle slide S (an invertible
   transvection v |-> v + c * v_j * e_i with i != j) conjugates the boundary
   maps to d_1' = S o d_1 and d_2' = d_2 o S^{-1}, preserves d_2' o d_1' = 0,
   and induces a Z-linear isomorphism on homology ker(d_2)/im(d_1) ≃ₗ
   ker(d_2')/im(d_1').
-/

namespace OMA.S_mo_492771

abbrev HandleVec (n : ℕ) := Fin (n + 1) → ℕ

def eulerChar {n : ℕ} (h : HandleVec n) : ℤ :=
  ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val * (h k : ℤ)

def bumpPair {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) (h : HandleVec n) : HandleVec n :=
  fun i => if i.val = k ∨ i.val = k + 1 then h i + 1 else h i

inductive CerfStep {n : ℕ} : HandleVec n → HandleVec n → Prop
  | create (h : HandleVec n) (k : ℕ) (hk : k + 1 ≤ n) : CerfStep h (bumpPair k hk h)
  | cancel (h : HandleVec n) (k : ℕ) (hk : k + 1 ≤ n) : CerfStep (bumpPair k hk h) h
  | slide (h : HandleVec n) : CerfStep h h

def transvection {b : ℕ} (i j : Fin b) (hij : i ≠ j) (c : ℤ) :
    (Fin b → ℤ) ≃ₗ[ℤ] (Fin b → ℤ) where
  toFun v l := if l = i then v i + c * v j else v l
  invFun v l := if l = i then v i - c * v j else v l
  left_inv v := by
    funext l
    by_cases hl : l = i
    · simp [hl, hij.symm]
    · simp [hl]
  right_inv v := by
    funext l
    by_cases hl : l = i
    · simp [hl, hij.symm]
    · simp [hl]
  map_add' v w := by
    funext l
    by_cases hl : l = i <;> simp [hl] <;> ring
  map_smul' r v := by
    funext l
    by_cases hl : l = i <;> simp [hl] <;> ring

theorem main :
  (∀ (n : ℕ), 1 ≤ n → ∀ h₁ h₂ : HandleVec n,
    Relation.ReflTransGen CerfStep h₁ h₂ ↔ eulerChar h₁ = eulerChar h₂) ∧
  (∀ {a b c : ℕ} (d₁ : (Fin a → ℤ) →ₗ[ℤ] (Fin b → ℤ))
    (d₂ : (Fin b → ℤ) →ₗ[ℤ] (Fin c → ℤ))
    (hcomp : d₂.comp d₁ = 0)
    (i j : Fin b) (hij : i ≠ j) (r : ℤ),
    let S := transvection i j hij r
    let d₁' := S.toLinearMap.comp d₁
    let d₂' := d₂.comp S.symm.toLinearMap
    d₂'.comp d₁' = 0 ∧
    Nonempty ((LinearMap.ker d₂ ⧸ (LinearMap.range d₁).comap (LinearMap.ker d₂).subtype) ≃ₗ[ℤ]
      (LinearMap.ker d₂' ⧸ (LinearMap.range d₁').comap (LinearMap.ker d₂').subtype))) := by
  sorry

end OMA.S_mo_492771
