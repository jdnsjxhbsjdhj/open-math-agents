import Mathlib

/-
MathOverflow 297228: when is a stunted projective space P_k^n an m-fold suspension of another
stunted projective space, does the action of the Steenrod algebra force m to be divisible by 4,
and what happens for P_3^5 and P_3^4?

The mod 2 cohomology of P_k^n has one class x^d for k <= d <= n and Sq^i x^d = binom(d, i) x^(d+i),
zero when d + i > n.  This is the object P k n below: a graded F_2 space with operations Sq^i.
Item (1) recalls the source of the formula: the total square of x is x + x^2.
(2) The m-fold suspension of H^*(P_k^n) is isomorphic to H^*(P_(k+m)^(n+m)), compatibly with all
    Sq^i, if and only if 2^c divides m, where 2^c is the least power of 2 that is at least the
    number n - k + 1 of cells.
(3) In particular with at least three cells m must be divisible by 4.  So an m-fold desuspension of
    a stunted projective space with at least three cells to another one has 4 dividing m.
(4) For an arbitrary desuspension, H^*(P_k^n) is the r-fold suspension of an unstable module (Sq^i
    vanishes on classes of degree below i) if and only if r <= k and r + i <= d whenever
    binom(d, i) is odd, k <= d and d + i <= n.
(5) The edge cases of the post.  For P_3^5 this allows exactly r <= 1, and the single desuspension
    allowed is not P_2^4; for P_3^4 it allows exactly r <= 2.

Caveats: these are statements on cohomology with its Sq^i, hence necessary conditions for spaces.
The spaces, the formula for Sq^i on them, the Freudenthal theorem and the James homeomorphism are
not formalized; in (4) unstable modules are not required to satisfy the Adem relations.
-/

namespace OMA.S_mo_297228

/-- A graded F_2 vector space with operations Sq^i, given by components from degree d to e. -/
structure SqMod where
  M : ℕ → Type
  acg : ∀ d, AddCommGroup (M d)
  mod : ∀ d, Module (ZMod 2) (M d)
  sq : ∀ _i d e : ℕ, M d →ₗ[ZMod 2] M e
  sq_deg : ∀ i d e, e ≠ d + i → sq i d e = 0

instance (A : SqMod) (d : ℕ) : AddCommGroup (A.M d) := A.acg d
instance (A : SqMod) (d : ℕ) : Module (ZMod 2) (A.M d) := A.mod d

/-- Degree d cohomology of P_k^n: a line for k <= d <= n, zero otherwise. -/
def H (k n d : ℕ) : Submodule (ZMod 2) (ZMod 2) where
  carrier := {v | d < k ∨ n < d → v = 0}
  add_mem' := fun ha hb h => by rw [ha h, hb h, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c v hv h => by rw [hv h, smul_zero]

/-- The mod 2 cohomology of P_k^n with Sq^i x^d = binom(d, i) x^(d+i). -/
def P (k n : ℕ) : SqMod where
  M := fun d => H k n d
  acg := fun _ => inferInstance
  mod := fun _ => inferInstance
  sq := fun i d e => if h : e = d + i ∧ e ≤ n then
      LinearMap.codRestrict (H k n e) (((d.choose i : ℕ) : ZMod 2) • (H k n d).subtype)
        (fun v h' => by
          have hv : (v : ZMod 2) = 0 := v.2 (by omega)
          simp [hv])
    else 0
  sq_deg := fun i d e h => dif_neg (fun h' => h h'.1)

/-- B is isomorphic to the r-fold suspension of A, compatibly with all Sq^i. -/
def IsSusp (r : ℕ) (A B : SqMod) : Prop :=
  (∀ d, d < r → Subsingleton (B.M d)) ∧
  ∃ f : ∀ d, A.M d ≃ₗ[ZMod 2] B.M (d + r),
    ∀ i d e x, f e (A.sq i d e x) = B.sq i (d + r) (e + r) (f d x)

/-- The instability condition satisfied by the cohomology of a space. -/
def Unstable (A : SqMod) : Prop := ∀ i d e, d < i → A.sq i d e = 0

theorem main : (∀ d : ℕ, (Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) ^ d =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C ((d.choose i : ℕ) : ZMod 2) * Polynomial.X ^ (d + i)) ∧
    (∀ k n m : ℕ, k ≤ n →
      (IsSusp m (P k n) (P (k + m) (n + m)) ↔ 2 ^ Nat.clog 2 (n - k + 1) ∣ m)) ∧
    (∀ k n m : ℕ, k + 2 ≤ n → IsSusp m (P k n) (P (k + m) (n + m)) → 4 ∣ m) ∧
    (∀ k n r : ℕ, k ≤ n → ((∃ A, Unstable A ∧ IsSusp r A (P k n)) ↔
      r ≤ k ∧ ∀ d i, k ≤ d → d + i ≤ n → Odd (d.choose i) → r + i ≤ d)) ∧
    ((∀ r : ℕ, (∃ A, Unstable A ∧ IsSusp r A (P 3 5)) ↔ r ≤ 1) ∧
      ¬ IsSusp 1 (P 2 4) (P 3 5) ∧
      (∀ r : ℕ, (∃ A, Unstable A ∧ IsSusp r A (P 3 4)) ↔ r ≤ 2)) := by
  sorry

end OMA.S_mo_297228
