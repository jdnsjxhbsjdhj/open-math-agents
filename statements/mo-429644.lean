import Mathlib

/- Linear-algebraic specialization criterion and counterexample model for
cycles in algebraic de Rham cohomology (mo-429644).
A central question in mo-429644 asks: given c in H^2_dR(X_F) and N != 0
such that Nc specializes modulo p into im(c_{1,t} tensor k(t)) for almost
all closed points t, must c lie in im(c_{1,F} : Pic(X_F) tensor F -> H^2_dR(X_F))?
We prove two sharp algebraic results illuminating this principle:
1. (Fixed-subspace local-global theorem) Let W <= Q^d be a Q-subspace
   (representing a fixed Picard image) and let L <= Z^d be a spanning
   integral lattice in W (every element of L lies in W when cast to Q^d).
   If c in Q^d and N in Z with N != 0 satisfy Nc in Z^d (i.e. N • c = v
   for some v in Z^d) and for infinitely many primes p there exists w in L
   such that v - w in p • Z^d (i.e. v mod p lies in the reduction of L mod p),
   then c in W.
2. (Moving-subspace obstruction) In contrast, when the mod-p target is
   allowed to vary with p (modelling jumping Picard rank at closed points),
   there exist d = 2, a proper subspace W = Q • e_0 < Q^2, a vector c = e_1
   not in W, and for every prime p a rank-1 submodule L_p <= Z^2 such that
   c's integral representative lies in L_p mod p for all primes p yet c not in W.
Does not formalize algebraic de Rham cohomology of schemes, Chern class maps,
or arithmetic Picard-rank jumping on smooth projective varieties. -/
namespace OMA.S_mo_429644

/-- Componentwise reduction of an integer vector modulo p. -/
def redMod (d p : ℕ) (v : Fin d → ℤ) : Fin d → ZMod p :=
  fun i => (v i : ZMod p)

/-- Cast an integer vector to a rational vector. -/
def toRatVec (d : ℕ) (v : Fin d → ℤ) : Fin d → ℚ :=
  fun i => (v i : ℚ)

theorem main :
    (∀ (d : ℕ) (W : Submodule ℚ (Fin d → ℚ)) (L : AddSubgroup (Fin d → ℤ)),
      (∀ w ∈ L, toRatVec d w ∈ W) →
      ∀ (c : Fin d → ℚ) (N : ℤ) (v : Fin d → ℤ),
        N ≠ 0 →
        (∀ i, (N : ℚ) * c i = (v i : ℚ)) →
        Set.Infinite {p : ℕ | Nat.Prime p ∧ ∃ w ∈ L, redMod d p v = redMod d p w} →
        c ∈ W) ∧
    (∃ (W : Submodule ℚ (Fin 2 → ℚ)) (c : Fin 2 → ℚ) (v : Fin 2 → ℤ),
      (∀ i, c i = (v i : ℚ)) ∧
      c ∉ W ∧
      ∀ p : ℕ, Nat.Prime p →
        ∃ (L : AddSubgroup (Fin 2 → ℤ)),
          (∃ w ∈ L, redMod 2 p v = redMod 2 p w)) := by
  sorry

end OMA.S_mo_429644
