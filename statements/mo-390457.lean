/-
PGL(2, k) as the faithful automorphism group of P^1 and trivial G-torsors

Source: https://mathoverflow.net/questions/390457
Identifying the classifying stack B PGL(2) = [Spec k / PGL(2)] with the
moduli stack M_{0,0} of genus-0 curves, the question asks how to recover the
standard quotient atlas q : Spec k -> [Spec k / PGL(2)] from the atlas q'
classified by P^1. A comment points out that P^1 classifies the trivial
PGL(2)-torsor (with automorphism group PGL(2)).

We formalize the exact linear-algebraic and group-torsor core over ANY field k:
1. Scalar center and PGL(2, k): define scalarSub k <= GL(Fin 2, k) as the
   subgroup of nonzero scalar matrices c • 1. It is a normal (even central)
   subgroup of GL(Fin 2, k), giving the quotient group PGL2 k = GL(2, k) / scalarSub k.
2. Exact kernel of the projective action on P^1(k): a matrix g in GL(Fin 2, k)
   preserves every 1-dimensional line in k^2 (for every nonzero v : Fin 2 -> k,
   exists c : k, g.mulVec v = c • v) IF AND ONLY IF g belongs to scalarSub k!
   Consequently, PGL2 k acts faithfully on the set of lines in k^2
   (modeled as Projectivization k (Fin 2 -> k) or nonzero vectors modulo kˣ).
3. Automorphism group of the trivial right G-torsor: for ANY group G, the
   group of right-G-equivariant bijections G -> G (satisfying phi (x * g) = phi x * g)
   is canonically isomorphic (MulEquiv) to G via phi |-> phi 1 (with inverse
   a |-> fun x => a * x), modeling Aut_{PGL(2)}(Isom(P^1, P^1)) ~= PGL(2)!

Not formalized: stack-theoretic 2-Yoneda equivalence between [Spec k / PGL(2)]
and the algebraic stack M_{0,0} of smooth proper genus-0 curves.

Conventions: Fields k and groups G live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_390457

/-- Subgroup of scalar matrices c • 1 in GL(2, k). -/
def scalarSub (k : Type u) [Field k] : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := { g | ∃ c : kˣ, (g : Matrix (Fin 2) (Fin 2) k) = (c : k) • (1 : Matrix (Fin 2) (Fin 2) k) }
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun {a b} ⟨c, hc⟩ ⟨d, hd⟩ =>
    ⟨c * d, by
      change (a : Matrix (Fin 2) (Fin 2) k) * (b : Matrix (Fin 2) (Fin 2) k) = ((c * d : kˣ) : k) • 1
      rw [hc, hd, smul_mul_smul_comm, mul_one]
      rfl⟩
  inv_mem' := fun {a} ⟨c, hc⟩ =>
    ⟨c⁻¹, by
      have hmul : (a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * a.val = 1 :=
        congrArg Units.val (inv_mul_cancel a)
      rw [hc, mul_smul_comm, mul_one] at hmul
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => (c⁻¹ : kˣ).val • M) hmul
      simpa [smul_smul, inv_mul_cancel₀ c.ne_zero] using h⟩

/-- Scalar matrices are central, hence normal in GL(2, k). -/
instance scalarSubNormal (k : Type u) [Field k] : (scalarSub k).Normal := by
  refine ⟨fun n ⟨c, hc⟩ g => ⟨c, ?_⟩⟩
  change g.val * n.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = (c : k) • 1
  rw [hc, mul_smul_comm, mul_one, smul_mul_assoc]
  have h1 : g.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = 1 :=
    congrArg Units.val (mul_inv_cancel g)
  rw [h1]

/-- The group of right-G-equivariant permutations of the trivial right G-torsor. -/
def torsorAut (G : Type u) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := { φ | ∀ x g : G, φ (x * g) = φ x * g }
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb x g => by
    change a (b (x * g)) = a (b x) * g
    rw [hb x g, ha (b x) g]
  inv_mem' := fun {a} ha x g => by
    apply a.injective
    have h1 := ha (a.symm x) g
    change a (a.symm (x * g)) = a (a.symm x * g)
    rw [a.apply_symm_apply, h1, a.apply_symm_apply]

theorem main : (∀ (k : Type u) [Field k] (g : Matrix.GeneralLinearGroup (Fin 2) k), (∀ v : Fin 2 → k, v ≠ 0 → ∃ c : k, g.val.mulVec v = c • v) ↔ g ∈ scalarSub k) ∧ (∀ (k : Type u) [Field k] (q : Matrix.GeneralLinearGroup (Fin 2) k ⧸ scalarSub k), (∀ (v : Fin 2 → k), v ≠ 0 → ∃ c : k, (Quotient.out q).val.mulVec v = c • v) → q = 1) ∧ (∀ (G : Type u) [Group G], Nonempty (torsorAut G ≃* G)) := by sorry

end OMA.S_mo_390457
