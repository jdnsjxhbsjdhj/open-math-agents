/-
Cohomology of flag varieties Fl_n: Bruhat Poincare polynomial, Euler characteristic, and regular representation

Source: https://mathoverflow.net/questions/227210
The question asks about the Weyl group W action on the cohomology of the flag
variety G/B. A comment notes that W acts naturally on G/T (homotopy equivalent to
G/B), and H*(G/T) is isomorphic as a W-module to the regular representation of W.

We formalize the exact combinatorial and representation-theoretic theorem for
type A_{n-1} (W = S_n, Fl_n = GL_n/B) and the regular representation of any finite
group W:
1. Inversion length invLen σ = |{(i, j) in Fin n x Fin n | i < j ∧ σ j < σ i}|
   (complex dimension of the Bruhat cell indexed by σ in Fl_n).
2. Exact Bruhat Poincare polynomial identity in Z[X]:
   for every n : Nat,
   sum_{σ : S_n} X^(invLen σ) = prod_{k=0}^{n-1} (1 + X + ... + X^k).
3. Consequences for H*(Fl_n) and even/odd Bruhat cells:
   - sum of Betti numbers equals |S_n| = n! = prod_{k=0}^{n-1} (k + 1)
     (matching dim_Q H*(G/T) = dim_Q Q[W]);
   - for n >= 2, the alternating sum sum_{σ : S_n} (-1)^(invLen σ) = 0
     (equal number of even- and odd-length permutations).
4. Regular representation of any finite group W over Q:
   - the trace of left multiplication L_g : (W -> Q) ->ₗ[Q] (W -> Q) equals
     |W| if g = 1 and 0 if g != 1;
   - the W-invariant subspace {f : W -> Q | forall g h, f (g * h) = f h} has
     exact dimension 1 (matching dim H^0(G/T) = 1).

Not formalized: Borel presentation H*(G/B, Q) ≃ Q[t]/I_+ and the W-equivariant
isomorphism H*(G/T, Q) ≃ Q[W].

Conventions: Explicit universe u for the finite group W; invLen via Finset.filter.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_227210

universe u

/-- Inversion count (Bruhat length) of a permutation σ in S_n. -/
def invLen {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

/-- Poincare polynomial prod_{k=0}^{n-1} (1 + X + ... + X^k) of the flag variety Fl_n. -/
noncomputable def flagPoincare (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), Polynomial.X ^ j

/-- Left regular representation operator on W -> Q. -/
def leftReg (W : Type u) [Group W] (g : W) : (W → ℚ) →ₗ[ℚ] (W → ℚ) where
  toFun f h := f (g⁻¹ * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left-invariant subspace (W-invariants) of the regular representation W -> Q. -/
def regInvSub (W : Type u) [Group W] : Submodule ℚ (W → ℚ) where
  carrier := { f : W → ℚ | ∀ g h : W, f (g * h) = f h }
  add_mem' := fun {a b} ha hb g h => by change a (g * h) + b (g * h) = a h + b h; rw [ha, hb]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {a} ha g h => by change c * a (g * h) = c * a h; rw [ha]

theorem main : (∀ n : ℕ, ∑ σ : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ invLen σ = flagPoincare n) ∧ (∀ n : ℕ, Fintype.card (Equiv.Perm (Fin n)) = ∏ k ∈ Finset.range n, (k + 1)) ∧ (∀ n : ℕ, 2 ≤ n → ∑ σ : Equiv.Perm (Fin n), (-1 : ℤ) ^ invLen σ = 0) ∧ (∀ (W : Type u) [Group W] [Fintype W] [DecidableEq W], (∀ g : W, LinearMap.trace ℚ (W → ℚ) (leftReg W g) = if g = 1 then (Fintype.card W : ℚ) else 0) ∧ Module.finrank ℚ (regInvSub W) = 1) := by sorry

end OMA.S_mo_227210
