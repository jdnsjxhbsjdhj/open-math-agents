/-
Artin-Schreier character sums on G_m^n and perverse-sheaf shift bounds

Source: https://mathoverflow.net/questions/181905
For tr : G_m^n -> A^1_{F_q} (sum of coordinates), a nontrivial additive
character psi : F_q -> Q_l^*, the Artin-Schreier sheaf L_psi, and a surjective
torus homomorphism p : G_m^n -> T given by n nontrivial cocharacters, the
question asks whether p_! tr^* L_psi is perverse, recalling Deligne (SGA 4.5)
that H^i(tr^* L_psi) = 0 for all i != n.

We formalize the exact finite-field character-sum trace, Kloosterman-sum
pushforward factorization, and perverse-sheaf shift core:
1. Exact Frobenius trace of H^bullet_c(G_m^n, tr^* L_psi):
   For ANY finite field F and ANY nontrivial additive character psi : AddChar F C
   (exists a : F, psi a != 1):
   - orthogonality: sum_{x : F} psi x = 0;
   - punctured affine line G_m: sum_{x : Fˣ} psi (x : F) = -1;
   - n-torus G_m^n with tr(x) = sum_i x_i:
       sum_{x : Fin n -> Fˣ} psi (sum_i (x i : F)) = (-1 : C) ^ n
     (matching the rank-1 cohomology concentrated in degree n, SGA 4.5!).
2. Pushforward Kloosterman-sum fiber decomposition:
   For ANY surjective map p : (Fin n -> Fˣ) -> T, defining the Kloosterman
   fiber sum Kl p psi t = sum_{x in univ.filter (p x = t)} psi (sum_i (x i : F)),
   we have sum_{t : T} Kl p psi t = (-1 : C) ^ n (Grothendieck-Lefschetz
   compatibility of R Gamma_c with p_!).
3. Perverse shift L_psi[n]:
   Shifting a complex H : Z -> Type supported strictly in degree n
   (forall i != n, Subsingleton (H i)) by [n] (Hshift i = H (i + n)) places
   its cohomology strictly in degree 0 (forall i != 0, Subsingleton (Hshift i)).

Not formalized: l-adic perverse-sheaf proof of whether p_! tr^* L_psi is
perverse for every surjective torus morphism p : G_m^n -> T.

Conventions: Finite fields F and torus bases T live in Type; characters take
values in C.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_181905

/-- Kloosterman fiber sum of tr^* L_psi along a map p : (Fin n -> Fˣ) -> T. -/
noncomputable def kloostermanFiber {F T : Type} [Field F] [Fintype F] [DecidableEq F] [DecidableEq T]
    {n : ℕ} (p : (Fin n → Fˣ) → T) (ψ : AddChar F ℂ) (t : T) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => p x = t), ψ (∑ i : Fin n, (x i : F))

theorem main : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ), (∃ a : F, ψ a ≠ 1) → (∑ x : F, ψ x = 0) ∧ (∑ x : Fˣ, ψ (x : F) = -1) ∧ (∀ n : ℕ, (∑ x : Fin n → Fˣ, ψ (∑ i : Fin n, (x i : F))) = (-1 : ℂ) ^ n)) ∧ (∀ (F T : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T] (n : ℕ) (p : (Fin n → Fˣ) → T) (ψ : AddChar F ℂ), (∃ a : F, ψ a ≠ 1) → (∑ t : T, kloostermanFiber p ψ t) = (-1 : ℂ) ^ n) ∧ (∀ (H : ℤ → Type) (n : ℤ), (∀ i : ℤ, i ≠ n → Subsingleton (H i)) → ∀ i : ℤ, i ≠ 0 → Subsingleton (H (i + n))) := by sorry

end OMA.S_mo_181905
