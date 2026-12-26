import Mathlib

/- Tate-module obstruction to lifting a special-fiber factorization through a fixed Neron model
(B. Cais, Lifting abelian varieties in the closed fiber of a fixed Neron model). Modeling an
l-adic Tate module of an abelian variety A_K with inertia group I as an additive group M with a
distributive monoid action of I, the special-fiber Tate module is the inertia-invariant subgroup
M^I. A morphism phi : M ->+ N into a good-reduction target (trivial inertia action) and an
isogeny f : P ->+ N (injective with finite cokernel) model A -> C and B_k -> C_k. The theorem
proves: (1) phi factors through f if and only if the induced map into the finite cokernel
N / im(f) vanishes (equivalently im(phi) <= im(f)); (2) if I acts trivially on M (good
reduction), special-fiber factorization implies generic-fiber factorization; and (3) in general
the answer is NO even when B_k lifts up to isogeny: there is an explicit unipotent semistable
action of Multiplicative Int on Int^3, an equivariant map phi : Int^3 ->+ Int, and a degree-2
isogeny f : Int ->+ Int (p |-> 2 p) such that phi restricted to M^I surjects onto im(f)
(yielding a unique surjective special-fiber factorization), yet phi does not factor through f
on M, with nonzero obstruction in Int / 2 Int. The scheme-theoretic realization of the
counterexample as an actual Neron model over a DVR is not formalized. -/
namespace OMA.S_mo_18765

def inertiaInv (I M : Type*) [Monoid I] [AddCommGroup M] [DistribMulAction I M] :
    AddSubgroup M where
  carrier := {m | ∀ σ : I, σ • m = m}
  add_mem' ha hb σ := by rw [smul_add, ha σ, hb σ]
  zero_mem' σ := smul_zero σ
  neg_mem' ha σ := by rw [smul_neg, ha σ]

theorem main :
    (∀ {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
      (φ : M →+ N) (f : P →+ N),
      Function.Injective f →
      ((∃ ψ : M →+ P, f.comp ψ = φ) ↔
        (QuotientAddGroup.mk' f.range).comp φ = 0)) ∧
    (∀ {I M N P : Type*} [Monoid I] [AddCommGroup M] [DistribMulAction I M]
      [AddCommGroup N] [AddCommGroup P]
      (φ : M →+ N) (f : P →+ N),
      (∀ σ : I, ∀ m : M, σ • m = m) →
      (∃ ψk : inertiaInv I M →+ P, f.comp ψk = φ.comp (inertiaInv I M).subtype) →
      ∃ ψ : M →+ P, f.comp ψ = φ) ∧
    (∃ (_act : DistribMulAction (Multiplicative ℤ) (ℤ × ℤ × ℤ))
       (φ : (ℤ × ℤ × ℤ) →+ ℤ)
       (f : ℤ →+ ℤ),
       (∀ σ : Multiplicative ℤ, ∀ m : ℤ × ℤ × ℤ, φ (@SMul.smul _ _ _act.toSMul σ m) = φ m) ∧
       Function.Injective f ∧
       Finite (ℤ ⧸ f.range) ∧
       Nat.card (ℤ ⧸ f.range) = 2 ∧
       (∀ m : ℤ × ℤ × ℤ, m ∈ @inertiaInv (Multiplicative ℤ) (ℤ × ℤ × ℤ) _ _ _act ↔ m.2.2 = 0) ∧
       (∃ ψk : @inertiaInv (Multiplicative ℤ) (ℤ × ℤ × ℤ) _ _ _act →+ ℤ,
         Function.Surjective ψk ∧
         f.comp ψk = φ.comp (@inertiaInv (Multiplicative ℤ) (ℤ × ℤ × ℤ) _ _ _act).subtype ∧
         ∀ ψk' : @inertiaInv (Multiplicative ℤ) (ℤ × ℤ × ℤ) _ _ _act →+ ℤ,
           f.comp ψk' = φ.comp (@inertiaInv (Multiplicative ℤ) (ℤ × ℤ × ℤ) _ _ _act).subtype →
             ψk' = ψk) ∧
       (¬ ∃ ψ : (ℤ × ℤ × ℤ) →+ ℤ, f.comp ψ = φ) ∧
       ((QuotientAddGroup.mk' f.range).comp φ ≠ 0)) := by
  sorry

end OMA.S_mo_18765
