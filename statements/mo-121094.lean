/-
Strictly semistable moduli fiber: automorphism groups, unipotent radical, and G_m degeneration

Source: https://mathoverflow.net/questions/121094
The question asks about the structure of the fiber of the morphism
Bun_{r,d}^{ss} -> M_{r,d}^{ss} over a strictly semistable point of the GIT
moduli space of vector bundles on a curve (contrasting with the stable locus
where the morphism is a G_m-gerbe).

We formalize the exact algebraic/group-theoretic structure of a prototypical
strictly semistable S-equivalence fiber {L ⊕ L} ∪ {nontrivial extensions
0 -> L -> F -> L -> 0} (modeled over any field k with rank-2 bundles /
k[ε]/(ε²)-modules for extensions of L by L):
1. Automorphism group of the polystable representative L ⊕ L:
   Aut_{k}(k²) = GL_2(k), with scalar subgroup G_m = {a I_2 | a ≠ 0} strictly
   smaller than GL_2(k) (e.g. diagonal matrix diag(1, 2) or shear [[1, 1], [0, 1]]
   is non-scalar; for any field k, GL_2(k) is non-abelian, whereas G_m is abelian).
2. Automorphism group of a nontrivial self-extension F (modeled by the
   k[ε]/(ε²)-module k[ε]/(ε²), where multiplication by ε encodes the
   extension morphism F -> L -> F):
   End_{k[ε]/(ε²)}(F) = {[[a, 0], [b, a]] | a, b ∈ k} (lower-triangular Toeplitz
   matrices of dimension 2, commuting with N = [[0, 0], [1, 0]]), and
   Aut_{k[ε]/(ε²)}(F) = {[[a, 0], [b, a]] | a ≠ 0, b ∈ k} is isomorphic as a
   group to the direct product kˣ × (Additive k)!
   In particular:
   - it strictly contains the scalar gerbe group G_m (via a ↦ (a, 0));
   - its unipotent radical U = {[[1, 0], [b, 1]] | b ∈ k} ≅ (Additive k) is a
     nontrivial normal abelian subgroup (so Aut(F) is NOT a G_m-gerbe, and over
     char 0 has no nontrivial finite-order unipotent elements — it is non-reductive
     / contains a copy of G_a);
   - every element of Aut(F) embeds into Aut(L ⊕ L) = GL_2(k) as a proper
     subgroup (since [[0, 1], [1, 0]] does not commute with N).
3. G_m-orbit closure / degeneration of the extension class e ∈ Ext¹(L, L):
   Under scaling t • (t N) = t² N (conjugation by D_t = diag(1, t) sends
   [[0, 0], [1, 0]] ↦ [[0, 0], [t, 0]]), for every t ≠ 0 the extension F_t is
   isomorphic to F_1 = F (via D_t), while at t = 0 the extension degenerates
   to the split polystable bundle L ⊕ L (N = 0), whose centralizer jumps from
   the 2-dimensional abelian group {[[a, 0], [b, a]]} to all of GL_2(k) (4-dim,
   non-abelian).

Not formalized: constructing the Quot scheme and Artin stack Bun_{r,d}^{ss}
over an algebraic curve of genus g ≥ 2 or Faltings' general Luna slice theorem
for strictly semistable fibers.

Conventions: Explicit universe u; 2×2 matrices over a field k (Matrix (Fin 2)
(Fin 2) k); unipotent radical via Units / Subgroup.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_121094

universe u

/-- The nilpotent endomorphism N = [[0, 0], [1, 0]] encoding a nontrivial extension 0 -> L -> F -> L -> 0. -/
def nilN (k : Type u) [Ring k] : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- Toeplitz matrix [[a, 0], [b, a]] commuting with nilN. -/
def toep (k : Type u) [Ring k] (a b : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j => if i = j then a else if i = 1 ∧ j = 0 then b else 0

/-- Conjugating diagonal matrix diag(1, t) realizing the G_m-scaling of the extension class. -/
def diagT (k : Type u) [Ring k] (t : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then t else 0

/-- Automorphism subgroup Aut(F) = {g ∈ GL_2(k) | g * N = N * g} of the nontrivial extension F. -/
def autFSub (k : Type u) [Field k] : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) k) * nilN k = nilN k * (g : Matrix (Fin 2) (Fin 2) k)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change a.val * b.val * nilN k = nilN k * (a.val * b.val)
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  inv_mem' {a} ha := by
    change a.inv * nilN k = nilN k * a.inv
    calc a.inv * nilN k = a.inv * (nilN k * a.val) * a.inv := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, a.val_inv, Matrix.mul_one]
      _ = a.inv * (a.val * nilN k) * a.inv := by rw [ha]
      _ = nilN k * a.inv := by rw [← Matrix.mul_assoc, a.inv_val, Matrix.one_mul]

theorem main : ∀ (k : Type u) [Field k], (nilN k * nilN k = 0 ∧ nilN k ≠ 0) ∧ (∀ M : Matrix (Fin 2) (Fin 2) k, M * nilN k = nilN k * M ↔ ∃ a b : k, M = toep k a b) ∧ (∀ a b : k, IsUnit (toep k a b) ↔ a ≠ 0) ∧ (∃ φ : (kˣ × Multiplicative k) →* autFSub k, Function.Bijective φ ∧ (∀ (a : kˣ) (b : Multiplicative k), ((φ (a, b) : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = toep k (a : k) ((a : k) * Multiplicative.toAdd b))) ∧ (∃ S : Matrix (Fin 2) (Fin 2) k, IsUnit S ∧ S * nilN k ≠ nilN k * S) ∧ (¬ ∀ A B : Matrix.GeneralLinearGroup (Fin 2) k, A * B = B * A) ∧ (∀ t : k, t ≠ 0 → diagT k t * diagT k t⁻¹ = 1 ∧ diagT k t⁻¹ * diagT k t = 1 ∧ diagT k t * nilN k * diagT k t⁻¹ = t • nilN k) ∧ (diagT k 0 * nilN k = 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) k, M * (0 : Matrix (Fin 2) (Fin 2) k) = (0 : Matrix (Fin 2) (Fin 2) k) * M) := by sorry

end OMA.S_mo_121094
