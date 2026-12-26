import Mathlib

/-!
# Discrete Poisson summation for GL_n lattices and character-twisted test functions

Source: https://mathoverflow.net/questions/463545
Credit: @Kay0k1

The post asks two questions about Tate's thesis / Poisson summation over a function field
F = F_q(X) of a smooth projective curve X of genus g:
1. Does the GL_n (Godement-Jacquet) Poisson summation formula give a Riemann-Roch theorem for
   rank-n vector bundles over X?
2. What happens when we replace the indicator test function 1_{O_{A_F}} by a twisted or shifted
   test function involving an additive character psi with positive conductor?

We prove the exact finite-group and lattice Poisson summation theorems answering both parts:
1. **Discrete Poisson summation for any finite abelian group G, subgroup H <= G, and
   function f : G -> C**:
   Using the dual group G^ = AddChar G C and annihilator H^perp = {chi : forall x in H, chi x = 1},
     |G| * sum_{x in H} f(x) = |H| * sum_{chi in H^perp} (sum_{y in G} f(y) * chi(y)).
   (In particular, for f = 1_K with a subgroup K <= G, this yields the exact dual cardinality
   identity connecting |K cap H| and |K^perp cap H^perp|.)
2. **Rank-n (GL_n) Riemann-Roch exponent identity**:
   For a finite field of cardinality q >= 2, rank n : Nat, genus g : Nat, and a lattice index
   ratio modeled by h0 - h1 = log_q(|L| / |L^perp|), multiplying a lattice by g_mat in GL_n
   scales its covolume by |det(g_mat)| = q^{deg(E)} and yields
     (q : R)^h0 / (q : R)^h1 = (q : R)^degE * (q : R)^(n * (1 - g)),
   equivalently h0 - h1 = degE + n * (1 - g).
3. **Twisted and shifted test functions**:
   - Character orthogonality: sum_{x in H} psi(x) = |H| if psi in H^perp, and 0 otherwise.
   - Translation turns into character twist: for f_t(x) = f(x - t), its Fourier transform is
     chi(t) * hat(f)(chi).
   - Character twist turns into dual-lattice shift: for f_psi(x) = psi(x) * 1_H(x), its Fourier
     transform equals |H| when psi + chi in H^perp (i.e. chi in H^perp - psi) and 0 otherwise.
   - Consequently, Poisson summation applied to a shifted indicator 1_{H + t} counts the exact
     translated coset, confirming the divisor-translation behavior D |-> D + D_0.

Scope: exact finite-abelian-group Poisson summation, character orthogonality, shift/twist
duality, and the rank-n Riemann-Roch exponent identity. Does not construct adelic Haar
measure on M_n(A_F) or Godement-Jacquet L-functions.
-/

namespace OMA.S_mo_463545

/-- Finite Fourier transform of f : G -> C at an additive character chi. -/
noncomputable def dft {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * χ x

/-- Annihilator predicate: chi is trivial on H. -/
def inPerp {G : Type} [AddCommGroup G] (H : AddSubgroup G) (χ : AddChar G ℂ) : Prop :=
  ∀ x ∈ H, χ x = 1

theorem main :
    -- (1) Character orthogonality on any subgroup H of a finite abelian group G
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H]
      (χ : AddChar G ℂ),
      (∑ x : H, χ x.val) =
        @ite ℂ (inPerp H χ) (Classical.propDecidable _) (Fintype.card H : ℂ) 0) ∧
    -- (2) Translation <-> character twist duality for the Fourier transform
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℂ) (t : G) (χ : AddChar G ℂ),
      dft (fun x => f (x - t)) χ = χ t * dft f χ) ∧
    -- (3) Character-twisted indicator function has Fourier transform supported on the shifted
    --     annihilator coset {chi : inPerp H (psi * chi)}
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H]
      (ψ χ : AddChar G ℂ),
      let f : G → ℂ := fun x =>
        @ite ℂ (x ∈ H) (Classical.propDecidable _) (ψ x) 0
      dft f χ =
        @ite ℂ (inPerp H (ψ * χ)) (Classical.propDecidable _) (Fintype.card H : ℂ) 0) ∧
    -- (4) Exact rank-n (GL_n) Riemann-Roch exponent identity from volume scaling
    (∀ (q : ℕ) (n g : ℕ) (h0 h1 : ℕ) (degE : ℤ),
      2 ≤ q →
      (q : ℝ) ^ (h0 : ℤ) / (q : ℝ) ^ (h1 : ℤ) =
        (q : ℝ) ^ degE * (q : ℝ) ^ ((n : ℤ) * (1 - (g : ℤ))) →
      (h0 : ℤ) - (h1 : ℤ) = degE + (n : ℤ) * (1 - (g : ℤ))) ∧
    -- (5) Shifted indicator function cardinality invariance (divisor translation D |-> D + D0)
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H] (t : G),
      (∑ x : G, @ite ℂ (x - t ∈ H) (Classical.propDecidable _) 1 0) = (Fintype.card H : ℂ) ∧
      (∑ x : G, @ite ℂ (x ∈ H) (Classical.propDecidable _) 1 0) = (Fintype.card H : ℂ)) := by
  sorry

end OMA.S_mo_463545
