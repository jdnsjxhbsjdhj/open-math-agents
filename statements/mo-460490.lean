import Mathlib

/-!
# Direct Limits of Rings, Projective Limits of Vector Bundles, and Total Differential Operators

Source: https://mathoverflow.net/questions/460490

This file formalizes the algebraic core of the infinite jet prolongation framework discussed in
the question body and answer of MathOverflow 460490 (*Precise definition of a linear total
differential operator*):
1. **Direct limit of commutative rings `F_∞ = colim_r F_r` (question body):**
   Given a directed system of commutative rings `(F r)_{r : ℕ}` with transition ring
   homomorphisms `ι h : F r →+* F s` (`h : r ≤ s`) satisfying `ι_refl` and `ι_comp`, construct
   the direct limit commutative ring `DirectLimitRing F ι` with canonical maps
   `toDirectLimit r : F r →+* DirectLimitRing F ι`, prove the universal property (existence and
   uniqueness of an induced ring hom into any commutative ring `S`), and prove that every
   `toDirectLimit r` is injective when all transition maps `ι h` are injective.
2. **Projective limit of modules / vector bundles `E_∞ = lim_r E_r` (answer):**
   Given an inverse system of `R`-modules `(E r)_{r : ℕ}` (representing vector bundles over
   `J^{r₀ + r}(π)`) with `R`-linear transition maps `η h : E s →ₗ[R] E r` (`h : r ≤ s`)
   satisfying `η_refl` and `η_comp`, define the projective limit `ProjLim E η` as the submodule
   of compatible sequences `{ γ : ∀ r, E r | ∀ {r s} (h : r ≤ s), η h (γ s) = γ r }`.
   Prove the universal property matching the answer's characterization of sections of `E_∞`:
   `R`-linear maps `M →ₗ[R] ProjLim E η` correspond bijectively (via an `R`-linear equivalence)
   to compatible sequences of `R`-linear maps `f r : M →ₗ[R] E r` with `(η h).comp (f s) = f r`.
3. **Total derivative and linear total differential operators on the jet algebra (question body):**
   Model the polynomial infinite jet algebra of a single dependent variable `y` over a
   commutative ring `k` as `MvPolynomial ℕ k` (variable `n` representing `y_n = ∂ⁿy/∂xⁿ`), with
   total derivative `totalDeriv : Derivation k (MvPolynomial ℕ k) (MvPolynomial ℕ k)` uniquely
   determined by `totalDeriv (X n) = X (n + 1)`. For `a : List (MvPolynomial ℕ k)`, define the
   total differential operator `totalOp k a f = ∑ j, a[j] * totalDeriv^[j] f`. Prove:
   - **Finite-order prolongation:** if all variables of `f` are `< r`, then all variables of
     `totalDeriv f` are `< r + 1`.
   - **Composition and order bound:** for any `a, b : List (MvPolynomial ℕ k)`, there exists
     `c : List (MvPolynomial ℕ k)` with `c.length ≤ a.length + b.length` such that
     `(totalOp k a).comp (totalOp k b) = totalOp k c` (total differential operators form a
     filtered algebra under composition).
   - **Uniqueness of coefficients (faithful symbol):** over any nontrivial commutative ring `k`,
     `totalOp k a = 0 ↔ ∀ j, a[j] = 0` (testing on `X m` with `m` above all variables appearing
     in `a`).

Conventions:
- Uses `CommRing`, `RingHom`, `Submodule`, `LinearMap`, `LinearEquiv`, `MvPolynomial`, and
  `Derivation` from Mathlib.

What is not stated:
- Smooth manifold topologies on `J^∞(π)`, Vinogradov's `FG`-category of projective modules,
  and non-holonomic jet bundles `J^r(J^s(π))` are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_460490

universe u

/-- Equivalence relation defining the direct limit of a directed system of rings indexed by `ℕ`. -/
def dirLimSetoid (F : ℕ → Type u) [∀ r, CommRing (F r)]
    (ι : ∀ {r s : ℕ}, r ≤ s → F r →+* F s)
    (hrefl : ∀ r, ι (le_refl r) = RingHom.id (F r))
    (hcomp : ∀ {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t), ι (h1.trans h2) = (ι h2).comp (ι h1)) :
    Setoid (Σ r : ℕ, F r) where
  r p q := ∃ (t : ℕ) (hp : p.1 ≤ t) (hq : q.1 ≤ t), ι hp p.2 = ι hq q.2
  iseqv :=
    { refl := fun p => ⟨p.1, le_refl _, le_refl _, by rw [hrefl]⟩
      symm := fun ⟨t, hp, hq, h⟩ => ⟨t, hq, hp, h.symm⟩
      trans := fun {p q w} ⟨t₁, hp1, hq1, h1⟩ ⟨t₂, hq2, hw2, h2⟩ =>
        ⟨max t₁ t₂, hp1.trans (le_max_left _ _), hw2.trans (le_max_right _ _), by
          have c1 := congrArg (fun f : F p.1 →+* F (max t₁ t₂) => f p.2)
            (hcomp hp1 (le_max_left t₁ t₂))
          have c2 := congrArg (fun f : F q.1 →+* F (max t₁ t₂) => f q.2)
            (hcomp hq1 (le_max_left t₁ t₂))
          have c3 := congrArg (fun f : F q.1 →+* F (max t₁ t₂) => f q.2)
            (hcomp hq2 (le_max_right t₁ t₂))
          have c4 := congrArg (fun f : F w.1 →+* F (max t₁ t₂) => f w.2)
            (hcomp hw2 (le_max_right t₁ t₂))
          dsimp only [RingHom.comp_apply] at c1 c2 c3 c4
          rw [c1, h1, ← c2, c3, h2, ← c4]⟩ }

/-- Underlying type of the direct limit commutative ring `colim_r F_r`. -/
def DirectLimitRing (F : ℕ → Type u) [∀ r, CommRing (F r)]
    (ι : ∀ {r s : ℕ}, r ≤ s → F r →+* F s)
    (hrefl : ∀ r, ι (le_refl r) = RingHom.id (F r))
    (hcomp : ∀ {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t), ι (h1.trans h2) = (ι h2).comp (ι h1)) :
    Type u :=
  Quotient (dirLimSetoid F ι hrefl hcomp)

/-- Canonical inclusion of stage `r` into `DirectLimitRing`. -/
def toDirLim {F : ℕ → Type u} [∀ r, CommRing (F r)]
    {ι : ∀ {r s : ℕ}, r ≤ s → F r →+* F s}
    {hrefl : ∀ r, ι (le_refl r) = RingHom.id (F r)}
    {hcomp : ∀ {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t), ι (h1.trans h2) = (ι h2).comp (ι h1)}
    (r : ℕ) (x : F r) : DirectLimitRing F ι hrefl hcomp :=
  Quotient.mk _ ⟨r, x⟩

/-- Projective limit submodule of compatible sequences in an inverse system of `R`-modules. -/
def ProjLim {R : Type u} [CommRing R] (E : ℕ → Type u)
    [∀ r, AddCommGroup (E r)] [∀ r, Module R (E r)]
    (η : ∀ {r s : ℕ}, r ≤ s → E s →ₗ[R] E r) : Submodule R (∀ r : ℕ, E r) where
  carrier := { γ | ∀ {r s : ℕ} (h : r ≤ s), η h (γ s) = γ r }
  add_mem' := fun ha hb _ _ h => by simp [map_add, ha h, hb h]
  zero_mem' := fun _ => by simp
  smul_mem' := fun c _ ha _ _ h => by simp [map_smul, ha h]

/-- Total derivative derivation `D(y_n) = y_{n+1}` on the polynomial infinite jet algebra. -/
noncomputable def totalDeriv (k : Type u) [CommRing k] :
    Derivation k (MvPolynomial ℕ k) (MvPolynomial ℕ k) :=
  MvPolynomial.mkDerivation k fun n => MvPolynomial.X (n + 1)

/-- Linear total differential operator `Δ(a)(f) = ∑ j < a.length, a[j] * D^[j](f)`. -/
noncomputable def totalOp (k : Type u) [CommRing k] (a : List (MvPolynomial ℕ k)) :
    MvPolynomial ℕ k →ₗ[k] MvPolynomial ℕ k :=
  match a with
  | [] => 0
  | c :: rest =>
    (LinearMap.mulLeft k c) + (totalOp k rest).comp (totalDeriv k).toLinearMap

/-- Direct limit ring structure & universal property, projective limit module universal property,
and total differential operator prolongation, composition order bound, and faithful symbol. -/
theorem main : (∀ (F : ℕ → Type u) [∀ r, CommRing (F r)] (ι : ∀ {r s : ℕ}, r ≤ s → F r →+* F s) (hrefl : ∀ r, ι (le_refl r) = RingHom.id (F r)) (hcomp : ∀ {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t), ι (h1.trans h2) = (ι h2).comp (ι h1)), ∃ (_ : CommRing (DirectLimitRing F ι hrefl hcomp)) (inc : ∀ r, F r →+* DirectLimitRing F ι hrefl hcomp), (∀ r x, inc r x = toDirLim r x) ∧ (∀ {r s} (h : r ≤ s), (inc s).comp (ι h) = inc r) ∧ (∀ (S : Type u) [CommRing S] (g : ∀ r, F r →+* S), (∀ {r s} (h : r ≤ s), (g s).comp (ι h) = g r) → ∃! G : DirectLimitRing F ι hrefl hcomp →+* S, ∀ r, G.comp (inc r) = g r) ∧ ((∀ {r s} (h : r ≤ s), Function.Injective (ι h)) → ∀ r, Function.Injective (inc r))) ∧ (∀ (R : Type u) [CommRing R] (E : ℕ → Type u) [∀ r, AddCommGroup (E r)] [∀ r, Module R (E r)] (η : ∀ {r s : ℕ}, r ≤ s → E s →ₗ[R] E r) (M : Type u) [AddCommGroup M] [Module R M], ∃ e : (M →ₗ[R] ProjLim E η) ≃ { f : ∀ r, M →ₗ[R] E r // ∀ {r s : ℕ} (h : r ≤ s), (η h).comp (f s) = f r }, ∀ g r m, (e g).1 r m = (g m).1 r) ∧ (∀ (k : Type u) [CommRing k], (∀ (r : ℕ) (f : MvPolynomial ℕ k), (∀ n ∈ f.vars, n < r) → ∀ n ∈ (totalDeriv k f).vars, n < r + 1) ∧ (∀ (a b : List (MvPolynomial ℕ k)), ∃ c : List (MvPolynomial ℕ k), c.length ≤ a.length + b.length ∧ (totalOp k a).comp (totalOp k b) = totalOp k c) ∧ (∀ [Nontrivial k] (a : List (MvPolynomial ℕ k)), totalOp k a = 0 ↔ ∀ x ∈ a, x = 0)) := by sorry

end OMA.S_mo_460490
